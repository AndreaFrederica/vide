use hir_def::{
    Ident,
    container::OwnerRef,
    def_id::DefId,
    expr::{
        Expr, ExprId, UnaryOp,
        data_ty::{BuiltinDataTy, BuiltinDataTyId, Dimension, TypePathRecovery},
    },
    literal::Literal,
    module::ModuleKind,
    owner::OwnerId,
    subroutine::SubroutineKind,
    symbol::{DefOriginLoc, Resolution},
    typedef::TypedefId,
};
use syntax::SyntaxKind;
use triomphe::Arc;

use crate::{
    compatibility::{compatibility, is_typed_value, packed_bit_width},
    db::TyDb,
    display::{HirDisplay, HirDisplayError},
    infer::normalize_data_ty,
    members::members_of_ty,
    ty::{BuiltinTy, Ty, TyResult},
};

/// A diagnostic produced while determining a semantic type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeDiagnostic {
    TypedefCycle(OwnerRef<TypedefId>),
    InvalidTypePath(TypePathRecovery),
    UnsupportedDataType(SyntaxKind),
}

/// Semantic type information returned by the type system.
///
/// The representation and salsa query result stay private so callers do not
/// depend on inference internals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Type(Arc<TyResult>);

impl Type {
    pub fn unknown() -> Self {
        Self(Arc::new(TyResult::new(Ty::Unknown)))
    }

    pub fn diagnostics(&self) -> &[TypeDiagnostic] {
        &self.0.diagnostics
    }

    pub(crate) fn ty(&self) -> &Ty {
        &self.0.ty
    }
}

impl From<TyResult> for Type {
    fn from(result: TyResult) -> Self {
        Self(Arc::new(result))
    }
}

/// A named member and its semantic type.
#[derive(Debug, Clone)]
pub struct Member {
    name: Ident,
    ty: Type,
}

impl Member {
    pub fn name(&self) -> &Ident {
        &self.name
    }

    pub fn ty(&self) -> &Type {
        &self.ty
    }

    pub fn into_name(self) -> Ident {
        self.name
    }
}

/// Result of comparing two known semantic value types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compatibility {
    Compatible,
    Incompatible,
    Unknown,
}

/// Stable interface to semantic typing.
///
/// Salsa queries, HIR arena access, normalization, and type representation are
/// implementation details behind this interface.
#[derive(Clone, Copy)]
pub struct TypeSystem<'db> {
    db: &'db dyn TyDb,
}

impl<'db> TypeSystem<'db> {
    pub fn new(db: &'db dyn TyDb) -> Self {
        Self { db }
    }

    pub fn type_of_expr(&self, expr: OwnerRef<ExprId>) -> Type {
        self.db.infer_expr(expr)
    }

    pub fn type_of_resolution(&self, resolution: Resolution<DefId>) -> Type {
        self.db.infer_path_resolution(resolution)
    }

    pub fn type_of_def(&self, def: DefId) -> Type {
        self.type_of_resolution(Resolution::Unique(def))
    }

    pub fn packed_integer_width_of_def(&self, def: DefId) -> Option<u64> {
        let ty = self.type_of_def(def);
        packed_bit_width(self.db, ty.ty())
    }

    pub fn literal_packed_range_of_def(&self, def: DefId) -> Option<[i32; 2]> {
        let dimensions = self.literal_packed_dimensions_of_def(def)?;
        match dimensions.as_slice() {
            [] => Some([0, 0]),
            [range] => Some(*range),
            _ => None,
        }
    }

    fn packed_vector_type_of_def(&self, def: DefId) -> Option<(BuiltinDataTyId, OwnerId)> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let declarations = declaration.cont_id.data(self.db);
        if !declarations.declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Builtin(BuiltinTy::Data { id, container }) = ty else {
            return None;
        };
        matches!(id.get(), BuiltinDataTy::Vector { .. }).then(|| (id.clone(), *container))
    }

    pub fn packed_dimension_count_of_def(&self, def: DefId) -> Option<usize> {
        let (id, _) = self.packed_vector_type_of_def(def)?;
        match id.get() {
            BuiltinDataTy::Vector { dimensions, .. } => Some(dimensions.len()),
            _ => None,
        }
    }

    pub fn literal_packed_dimensions_of_def(&self, def: DefId) -> Option<Vec<[i32; 2]>> {
        let (id, container) = self.packed_vector_type_of_def(def)?;
        let BuiltinDataTy::Vector { dimensions, .. } = id.get() else { return None };
        let data = container.data(self.db);
        let bound = |expr| {
            let (literal, negative) = match data.expr(expr) {
                Expr::Unary { op: UnaryOp::Neg, expr } => (data.expr(*expr), true),
                Expr::Unary { op: UnaryOp::Pos, expr } => (data.expr(*expr), false),
                literal => (literal, false),
            };
            let Expr::Literal(Literal::Int(value)) = literal else {
                return None;
            };
            let value: i64 = value.serialize(10).parse().ok()?;
            let value = if negative { value.checked_neg()? } else { value };
            i32::try_from(value).ok()
        };
        dimensions.iter().map(|dimension| {
            let Some(Dimension::Range(left, right)) = dimension else { return None };
            Some([bound(*left)?, bound(*right)?])
        }).collect()
    }

    pub fn enum_member_packed_shape(&self, def: DefId) -> Option<(u64, bool)> {
        let DefOriginLoc::EnumMember { enum_id, .. } = def.declaration_origin(self.db).loc(self.db)
        else {
            return None;
        };
        let data = enum_id.cont_id.data(self.db);
        let Some(base) = data.enum_def(enum_id.value).base_ty.clone() else {
            return Some((32, true));
        };
        let resolved = normalize_data_ty(self.db, enum_id.cont_id, base);
        let mut ty = &resolved.ty;
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Builtin(BuiltinTy::Data { id, .. }) = ty else {
            return None;
        };
        let signed = match id.get() {
            BuiltinDataTy::Int { signing, .. } | BuiltinDataTy::Vector { signing, .. } => *signing,
            _ => return None,
        };
        Some((packed_bit_width(self.db, ty)?, signed))
    }

    pub fn packed_signedness_of_def(&self, def: DefId) -> Option<bool> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let data = declaration.cont_id.data(self.db);
        if !data.declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        match ty {
            Ty::Builtin(BuiltinTy::Data { id, .. }) => match id.get() {
                BuiltinDataTy::Int { signing, .. } => Some(*signing),
                BuiltinDataTy::Vector { signing, dimensions, .. } if dimensions.len() <= 1 => {
                    Some(*signing)
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn package_packed_struct(&self, def: DefId) -> Option<DefId> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        if !declaration.cont_id.data(self.db).declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        let mut alias = None;
        while let Ty::Alias { typedef, target } = ty {
            alias = Some(*typedef);
            ty = target;
        }
        let Ty::Struct(structure) = ty else { return None };
        let typedef = alias?;
        if typedef.cont_id != structure.cont_id ||
            typedef.cont_id.module_kind(self.db) != Some(ModuleKind::Package) ||
            !structure.cont_id.data(self.db).struct_def(structure.value).packed
        {
            return None;
        }
        Some(DefId::from_source(self.db, DefOriginLoc::Typedef(typedef)))
    }

    /// For a single word index, indicate whether it leaves a packed vector.
    pub fn word_index_leaves_packed_vector(&self, def: DefId) -> Option<bool> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let data = declaration.cont_id.data(self.db);
        let unpacked = match data.declarator(declaration.value).dimensions.as_slice() {
            [Some(Dimension::Range(_, _) | Dimension::Size(_))] => true,
            [] => false,
            _ => return None,
        };
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let packed_dimensions = match ty {
            Ty::Builtin(BuiltinTy::Data { id, .. }) => match id.get() {
                BuiltinDataTy::Int { .. } => 1,
                BuiltinDataTy::Vector { dimensions, .. } => dimensions.len(),
                _ => 0,
            },
            _ => 0,
        };
        if unpacked {
            Some(packed_dimensions == 1)
        } else {
            (packed_dimensions == 2).then_some(true)
        }
    }

    pub fn type_of_subroutine_return(&self, subroutine: OwnerId) -> Type {
        match &self.db.subroutine(subroutine).kind {
            SubroutineKind::Function { return_ty: Some(return_ty) } => {
                normalize_data_ty(self.db, subroutine, return_ty.clone()).into()
            }
            SubroutineKind::Function { return_ty: None } | SubroutineKind::Task => Type::unknown(),
        }
    }

    pub fn members(&self, ty: &Type) -> Vec<Member> {
        members_of_ty(self.db, ty.ty())
            .into_iter()
            .map(|member| Member { name: member.name, ty: TyResult::new(member.ty).into() })
            .collect()
    }

    pub fn compatibility(&self, expected: &Type, candidate: &Type) -> Compatibility {
        compatibility(self.db, expected.ty(), candidate.ty())
    }

    pub fn is_typed_value(&self, ty: &Type) -> bool {
        is_typed_value(self.db, ty.ty())
    }

    pub fn display_source(&self, ty: &Type) -> Result<String, HirDisplayError> {
        ty.ty().display_source(self.db)
    }

    pub fn display_declaration(&self, ty: &Type) -> Result<Option<String>, HirDisplayError> {
        match ty.ty() {
            Ty::Unknown
            | Ty::Error
            | Ty::Void
            | Ty::Module(_)
            | Ty::GenerateBlock(_)
            | Ty::Block(_) => Ok(None),
            _ => self.display_source(ty).map(Some),
        }
    }
}
