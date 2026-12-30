//! Per-file source AST identity.
//!
//! `SourceAstId` is a stable path identity, not an arena ordinal. The path is
//! made from syntax kind, parent path, and the occurrence among direct
//! siblings of the same kind. Existing item/header nodes therefore keep their
//! id when an unrelated body grows, while a structural insertion is allowed
//! to change the ids of later siblings of the same kind.

use std::{
    hash::{Hash, Hasher},
    sync::OnceLock,
};

use preproc_expand::file::HirFileId;
use rustc_hash::{FxHashMap, FxHasher};
use syntax::{SyntaxKind, SyntaxNode, SyntaxTree, ptr::SyntaxNodePtr};
use triomphe::Arc;

use crate::db::HirDefDb;

/// Database-interned identity of a parsed HIR file.
///
/// `HirFileId` is a plain value from the preprocessing layer. Interning it at
/// this seam gives every file-derived query one real Salsa key instead of the
/// tuple-interning `_key: ()` workaround.
#[salsa::interned(unsafe(no_lifetime), revisions = usize::MAX, debug)]
pub struct SyntaxFileId {
    #[returns(copy)]
    pub hir_file: HirFileId,
}

/// A file-local identity for one syntax node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SourceAstId(pub u128);

impl SourceAstId {
    pub const fn from_raw(raw: u128) -> Self {
        Self(raw)
    }

    pub const fn raw(self) -> u128 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct StableSegment {
    kind: SyntaxKind,
    occurrence: u32,
}

/// A parent link shares the prefix of every sibling's structural path.
/// `child` is the fast route within this revision. The stable segment
/// still identifies the child in a new tree with different token offsets.
#[derive(Debug, Clone, PartialEq, Eq)]
struct NodeEntry {
    parent: u32,
    child: u32,
    segment: StableSegment,
}

#[derive(Debug, Clone)]
struct DisplayPointers {
    by_preorder: Vec<Option<SyntaxNodePtr>>,
    by_ptr: FxHashMap<SyntaxNodePtr, Option<SourceAstId>>,
}

/// The node table behind [`SourceAstId`]. Unique root-buffer nodes retain an
/// O(1) pointer; nodes with duplicate display pointers (macro expansion) are
/// resolved by their syntax-node identity and structural path. `by_preorder`
/// records each id's depth-first preorder index so source positions can be
/// compared within one revision without touching revision-local ranges.
#[derive(Debug, Clone)]
pub struct AstIdMap {
    tree: SyntaxTree,
    nodes: Vec<NodeEntry>,
    display: OnceLock<DisplayPointers>,
    by_identity: FxHashMap<usize, SourceAstId>,
    by_preorder: FxHashMap<SourceAstId, u32>,
}

// All tables are derived from the same immutable tree. Looking up source
// coordinates must never change the equality of a memoized query result.
impl PartialEq for AstIdMap {
    fn eq(&self, other: &Self) -> bool {
        self.tree == other.tree
    }
}

impl Eq for AstIdMap {}

impl AstIdMap {
    pub(crate) fn from_source(tree: &SyntaxTree) -> Self {
        // Retain the shared tree while the table contains its node identities.
        let mut map = Self {
            tree: tree.clone(),
            nodes: Vec::new(),
            display: OnceLock::new(),
            by_identity: FxHashMap::default(),
            by_preorder: FxHashMap::default(),
        };
        let root = tree.root();
        let mut path = Vec::new();
        map.insert(root, SourceAstId(0), 0, 0, StableSegment { kind: root.kind(), occurrence: 0 });
        let mut frames = vec![(0, root.children_with_idx(), FxHashMap::default())];
        while let Some((parent, children, counts)) = frames.last_mut() {
            let Some((index, element)) = children.next() else {
                frames.pop();
                path.pop();
                continue;
            };
            let Some(node) = element.as_node() else { continue };
            let kind = node.kind();
            let count = counts.entry(kind).or_insert(0);
            let segment = StableSegment { kind, occurrence: *count };
            *count += 1;
            path.push(segment);

            // Each (parent path, kind, occurrence) is unique in the walk.
            let mut salt = 0;
            let mut id = stable_id(&path, salt);
            while map.by_preorder.contains_key(&id) {
                salt += 1;
                id = stable_id(&path, salt);
            }
            let preorder = map.insert(node, id, *parent, index as u32, segment);
            frames.push((preorder, node.children_with_idx(), FxHashMap::default()));
        }
        map
    }

    fn insert(
        &mut self,
        node: SyntaxNode<'_>,
        id: SourceAstId,
        parent: u32,
        child: u32,
        segment: StableSegment,
    ) -> u32 {
        let preorder = self.nodes.len() as u32;
        self.nodes.push(NodeEntry { parent, child, segment });
        self.by_identity.insert(node.identity(), id);
        self.by_preorder.insert(id, preorder);
        preorder
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn ptr(&self, id: SourceAstId) -> Option<SyntaxNodePtr> {
        let index = self.preorder(id)? as usize;
        let ptr = self.display_pointers().by_preorder[index]?;
        (self.id_of_ptr(ptr) == Some(id)).then_some(ptr)
    }

    // Workspace indexing needs structural identities for every file but
    // display coordinates only for files queried by the editor. Resolve all
    // coordinates in a requested file together to detect macro collisions.
    fn display_pointers(&self) -> &DisplayPointers {
        self.display.get_or_init(|| {
            let mut by_preorder = vec![None; self.nodes.len()];
            let mut by_ptr = FxHashMap::default();
            for event in self.tree.root().node_preorder() {
                let syntax::WalkEvent::Enter(node) = event else { continue };
                let Some(ptr) = SyntaxNodePtr::try_from_node(node) else { continue };
                let id = self.by_identity[&node.identity()];
                by_preorder[self.by_preorder[&id] as usize] = Some(ptr);
                by_ptr.entry(ptr).and_modify(|id| *id = None).or_insert(Some(id));
            }
            DisplayPointers { by_preorder, by_ptr }
        })
    }

    /// Depth-first preorder index of a node within its file. Comparable only
    /// within one revision; the stable path identity is the cross-revision
    /// key while this ordinal orders nodes by source position.
    pub fn preorder(&self, id: SourceAstId) -> Option<u32> {
        self.by_preorder.get(&id).copied()
    }

    pub fn node<'tree>(
        &self,
        id: SourceAstId,
        tree: &'tree SyntaxTree,
    ) -> Option<SyntaxNode<'tree>> {
        let mut index = self.preorder(id)?;
        let mut node = tree.root();
        let same_tree = &self.tree == tree;
        if !same_tree && let Some(node) = self.ptr(id).and_then(|ptr| ptr.to_node(tree)) {
            return Some(node);
        }
        let mut path = Vec::new();
        while index != 0 {
            let entry = &self.nodes[index as usize];
            path.push(entry);
            index = entry.parent;
        }
        for entry in path.into_iter().rev() {
            node = if same_tree {
                node.child_node(entry.child as usize)?
            } else {
                node.children()
                    .filter_map(|element| element.as_node())
                    .filter(|child| child.kind() == entry.segment.kind)
                    .nth(entry.segment.occurrence as usize)?
            };
        }
        Some(node)
    }

    pub fn id_of_node(&self, node: SyntaxNode<'_>) -> Option<SourceAstId> {
        self.by_identity
            .get(&node.identity())
            .copied()
            .or_else(|| SyntaxNodePtr::try_from_node(node).and_then(|ptr| self.id_of_ptr(ptr)))
    }

    pub fn id_of_node_in_tree(
        &self,
        tree: &SyntaxTree,
        target: SyntaxNode<'_>,
    ) -> Option<SourceAstId> {
        if target.tree_root() != tree.root() {
            return None;
        }
        self.by_identity.get(&target.identity()).copied()
    }

    pub fn id_of_ptr(&self, ptr: SyntaxNodePtr) -> Option<SourceAstId> {
        self.display_pointers().by_ptr.get(&ptr).copied().flatten()
    }
}

fn stable_id(path: &[StableSegment], salt: u64) -> SourceAstId {
    let mut hi = FxHasher::default();
    path.hash(&mut hi);
    salt.hash(&mut hi);
    let mut lo = FxHasher::default();
    0x9e37_79b9_u64.hash(&mut lo);
    path.hash(&mut lo);
    salt.hash(&mut lo);
    SourceAstId((hi.finish() as u128) << 64 | lo.finish() as u128)
}

#[salsa::tracked(lru = 1024, returns(clone))]
pub(crate) fn ast_id_map(db: &dyn HirDefDb, file: SyntaxFileId) -> Arc<AstIdMap> {
    Arc::new(AstIdMap::from_source(&db.parse(file.hir_file(db))))
}

pub(crate) fn set_ast_id_map_lru_capacity(db: &mut dyn HirDefDb, capacity: usize) {
    ast_id_map::set_lru_capacity(db, capacity);
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};

    use syntax::SyntaxKind;

    use super::*;

    fn parse(text: &str) -> SyntaxTree {
        SyntaxTree::from_text(text, "test.sv", "test.sv")
    }

    #[test]
    fn stable_ids_are_unique_and_round_trip() {
        let tree = parse("module m; wire a; wire b; endmodule\n");
        let map = AstIdMap::from_source(&tree);
        let root = tree.root();
        assert_eq!(map.id_of_node(root), Some(SourceAstId(0)));

        let ids = collect_kind_ids(&map, &tree);
        let unique: HashSet<_> = ids.values().flatten().copied().collect();
        assert_eq!(unique.len(), map.len());
        assert!(ids.contains_key(&SyntaxKind::MODULE_DECLARATION));
        for id in unique {
            let node = map.node(id, &tree).expect("every AST id must resolve");
            assert_eq!(map.id_of_node(node), Some(id));
        }
    }

    #[test]
    fn structural_queries_defer_source_projection_without_changing_identity() {
        let tree = parse("module m; wire a; endmodule\n");
        let other_tree = parse("module m; wire a; endmodule\n");
        let map = AstIdMap::from_source(&tree);
        let copy = map.clone();
        let root = tree.root();
        let id = map.id_of_node_in_tree(&tree, root).unwrap();
        assert_eq!(map.id_of_node_in_tree(&other_tree, root), None);
        assert_eq!(map.node(id, &tree), Some(root));
        assert!(map.display.get().is_none());
        assert_eq!(map.ptr(id), Some(SyntaxNodePtr::from_node(root)));
        assert!(map.display.get().is_some());
        assert_eq!(map, copy);
        assert_ne!(map, AstIdMap::from_source(&other_tree));
    }

    #[test]
    fn macro_siblings_sharing_display_ranges_round_trip_by_child_index() {
        let tree = parse("`define PAIR wire left; wire right;\nmodule m; `PAIR `PAIR endmodule\n");
        let map = AstIdMap::from_source(&tree);
        let mut structural = 0;
        for event in tree.root().node_preorder() {
            let syntax::WalkEvent::Enter(node) = event else { continue };
            let id = map.id_of_node(node).unwrap();
            assert_eq!(map.node(id, &tree), Some(node));
            if map.ptr(id).is_none() {
                structural += 1;
            }
        }
        assert!(structural > 1);
    }

    #[test]
    fn preorder_ordinals_follow_source_order() {
        let tree = parse("module m; wire a; wire b; endmodule\n");
        let map = AstIdMap::from_source(&tree);
        let root = tree.root();
        assert_eq!(map.preorder(SourceAstId(0)), Some(0));

        let mut ordinals = Vec::new();
        for event in root.node_preorder() {
            let syntax::WalkEvent::Enter(node) = event else { continue };
            let id = map.id_of_node(node).expect("every node has an id");
            ordinals.push((map.preorder(id).expect("every id has a preorder"), id));
        }
        // Preorder ordinals are strictly increasing over a preorder walk.
        let mut sorted = ordinals.clone();
        sorted.sort_by_key(|(ordinal, _)| *ordinal);
        assert_eq!(ordinals, sorted);
        // The root's id is 0 with preorder 0; ids stay unique.
        assert_eq!(ordinals[0], (0, SourceAstId(0)));
        let unique: HashSet<_> = ordinals.iter().map(|(_, id)| *id).collect();
        assert_eq!(unique.len(), ordinals.len());
    }

    #[test]
    fn appending_a_member_does_not_renumber_existing_nodes() {
        let before = "module m; wire a; endmodule\n";
        let after = "module m; wire a; wire b; endmodule\n";
        let before_map = AstIdMap::from_source(&parse(before));
        let after_map = AstIdMap::from_source(&parse(after));
        let before_ids = collect_kind_ids(&before_map, &parse(before));
        let after_ids = collect_kind_ids(&after_map, &parse(after));

        for (kind, before_ids) in before_ids {
            let after_ids = &after_ids[&kind];
            assert_eq!(&after_ids[..before_ids.len()], before_ids.as_slice());
        }
        assert!(after_map.len() > before_map.len());
    }

    #[test]
    fn body_edits_keep_later_owner_ids() {
        let before = "module m; function void f(); endfunction module n; endmodule\n";
        let after = "module m; function void f(); wire x; endfunction module n; endmodule\n";
        let before_tree = parse(before);
        let after_tree = parse(after);
        let before_ids = collect_kind_ids(&AstIdMap::from_source(&before_tree), &before_tree);
        let after_ids = collect_kind_ids(&AstIdMap::from_source(&after_tree), &after_tree);
        assert_eq!(
            before_ids[&SyntaxKind::MODULE_DECLARATION],
            after_ids[&SyntaxKind::MODULE_DECLARATION]
        );
        assert_eq!(
            before_ids[&SyntaxKind::FUNCTION_DECLARATION],
            after_ids[&SyntaxKind::FUNCTION_DECLARATION]
        );
    }

    #[test]
    fn node_falls_back_to_stable_path_when_range_changes() {
        let before_tree = parse("module m; endmodule\n");
        let after_tree = parse("module m;");
        let map = AstIdMap::from_source(&before_tree);
        let module_id = collect_kind_ids(&map, &before_tree)[&SyntaxKind::MODULE_DECLARATION][0];

        let node = map.node(module_id, &after_tree).expect("stable path must resolve current AST");
        assert_eq!(node.kind(), SyntaxKind::MODULE_DECLARATION);
    }

    #[test]
    fn id_of_ptr_roundtrips() {
        let tree = parse("module m; endmodule\n");
        let map = AstIdMap::from_source(&tree);
        let root = tree.root();
        let id = map.id_of_node(root).expect("root must be numbered");
        assert_eq!(map.ptr(id), Some(SyntaxNodePtr::from_node(root)));
        assert_eq!(map.id_of_ptr(SyntaxNodePtr::from_node(root)), Some(id));
    }

    fn collect_kind_ids(
        map: &AstIdMap,
        tree: &SyntaxTree,
    ) -> HashMap<SyntaxKind, Vec<SourceAstId>> {
        let mut out = HashMap::new();
        for event in tree.root().node_preorder() {
            if let syntax::WalkEvent::Enter(node) = event
                && let Some(id) = map.id_of_node(node)
            {
                out.entry(node.kind()).or_insert_with(Vec::new).push(id);
            }
        }
        out
    }
}
