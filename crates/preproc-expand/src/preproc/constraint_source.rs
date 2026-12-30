use syntax::preproc::{EmittedToken, TokenOrigin, Trace};

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstraintToken {
    pub text: String,
    pub file_id: FileId,
    pub range: TextRange,
}

pub fn constraint_tokens(
    db: &dyn PreprocDb,
    file_id: FileId,
    anchor: TextRange,
    name: &str,
) -> PreprocResult<Option<Vec<ConstraintToken>>> {
    let mut query = ContextQuery::new(db, file_id);
    let mut agreed = None;
    let mut conflict = false;
    query.for_each_model(db, |model, mapped| {
        let parsed = db.parsed_compilation_unit(model);
        let tokens = parsed
            .preprocessor_trace()
            .as_ref()
            .and_then(|trace| read_constraint(trace, mapped, file_id, anchor, name));
        match (&agreed, tokens) {
            (_, None) => conflict = true,
            (None, Some(tokens)) => agreed = Some(tokens),
            (Some(previous), Some(tokens)) => conflict |= *previous != tokens,
        }
        Ok(())
    });
    query.finish()?;
    Ok(if conflict { None } else { agreed })
}

fn read_constraint(
    trace: &Trace,
    mapped: &MappedSourcePreprocModel,
    file_id: FileId,
    anchor: TextRange,
    name: &str,
) -> Option<Vec<ConstraintToken>> {
    let mut starts = trace.emitted_tokens.windows(3).enumerate().filter_map(|(index, tokens)| {
        if tokens[0].raw_text != "constraint"
            || tokens[1].raw_text != name
            || tokens[2].raw_text != "{"
        {
            return None;
        }
        let (source, range) = token_site(mapped, &tokens[0])?;
        (source == file_id && anchor.intersect(range).is_some_and(|range| !range.is_empty()))
            .then_some(index)
    });
    let start = starts.next()?;
    if starts.next().is_some() {
        return None;
    }
    let mut body = Vec::new();
    let mut depth = 1;
    for token in &trace.emitted_tokens[start + 3..] {
        match token.raw_text.as_str() {
            "{" => depth += 1,
            "}" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            let (closing_file, closing_range) = token_site(mapped, token)?;
            if mapped.model.include_graph().directives().iter().any(|include| {
                if matches!(include.status, SourceIncludeStatus::Resolved { .. }) {
                    return false;
                }
                let Ok((source, range)) = map_source_mapping_range(mapped, include.directive_range)
                else {
                    return true;
                };
                let Ok(source) = require_file_backed_source(&source) else {
                    return true;
                };
                (source == file_id
                    && range.start() >= anchor.start()
                    && (closing_file != file_id || range.start() < closing_range.start()))
                    || body.iter().any(|token: &ConstraintToken| {
                        token.file_id != file_id && token.file_id == source
                    })
            }) {
                return None;
            }
            return Some(body);
        }
        let (file_id, range) = token_site(mapped, token)?;
        body.push(ConstraintToken { text: token.raw_text.clone(), file_id, range });
    }
    None
}

fn token_site(
    mapped: &MappedSourcePreprocModel,
    token: &EmittedToken,
) -> Option<(FileId, TextRange)> {
    let source = match &token.origin {
        TokenOrigin::Source { token_range } => token_range,
        TokenOrigin::MacroBody { call_range, .. }
        | TokenOrigin::MacroArgument { call_range, .. }
        | TokenOrigin::Predefine { call_range, .. } => call_range,
        _ => return None,
    };
    let range = TextRange::new(
        TextSize::from(u32::try_from(source.range.start).ok()?),
        TextSize::from(u32::try_from(source.range.end).ok()?),
    );
    let (source, range) = map_source_mapping_range(
        mapped,
        SourceRange { source: PreprocSourceId::from(source.buffer_id), range },
    )
    .ok()?;
    match source {
        PreprocSourceMapping::RealFile(file_id) => Some((file_id, range)),
        _ => None,
    }
}
