//! Optional, declaration-specific type query. Inference runs after lowering
//! so even definitions declared later have bodies. Never execute a step.
use super::*;
use crate::infer;

pub(super) struct Query {
    at: Span,
    expression: Option<(E, HashMap<Local, Ty>, Option<usize>)>,
    known: Option<Ty>,
}

impl Compiler<'_> {
    pub(super) fn hover_expression(&mut self, names: &[ast::Ident], cx: &Cx, e: &E) {
        let Some(q) = &mut self.hover else {
            return;
        };
        let Some(i) = names.iter().position(|n| n.span == q.at) else {
            return;
        };
        let mut locals = cx.loose_tys.clone();
        locals.extend(cx.local_tys.clone());
        q.expression = Some((e.clone(), locals, (names.len() > 1).then_some(i)));
    }

    pub(super) fn hover_local(&mut self, name: &ast::Ident, cx: &Cx, l: Local) {
        let Some(q) = &mut self.hover else {
            return;
        };
        if name.span == q.at {
            q.known = cx
                .local_tys
                .get(&l)
                .or_else(|| cx.loose_tys.get(&l))
                .cloned();
        }
    }
}

/// Best-effort type under the source's default constant values.
pub fn inferred_type(src: &str, model: &ast::Model, at: Span) -> Option<String> {
    let mut c = Compiler::new(src, model, HashMap::new());
    c.hover = Some(Query {
        at,
        expression: None,
        known: None,
    });
    c.run();
    if c.diags
        .iter()
        .any(|d| d.severity == qedo_core::Severity::Error)
    {
        return None;
    }
    c.sync_model();
    let q = c.hover.take()?;
    let ty = if let Some((e, locals, part)) = q.expression {
        let t = infer::wide_ty_of(&c.m, &e, &|l| locals.get(&l).cloned())?;
        match part {
            Some(i) => infer::part_types(t)?.into_iter().nth(i)?,
            None => t,
        }
    } else if let Some(t) = q.known {
        t
    } else {
        let i = model
            .items
            .iter()
            .position(|item| matches!(&item.kind,ItemKind::Const{name,..} if name.span==at))?;
        let Lazy::Done(Some(v)) = c.consts.get(&i)? else {
            return None;
        };
        Ty::OneOf(Arc::new([v.clone()].into()))
    };
    let shown = match infer::only(&ty) {
        Some(Value::Int(_)) => "int".into(),
        Some(Value::Bool(_)) => "bool".into(),
        _ => ty.show(&c.m),
    };
    Some(shown)
}
