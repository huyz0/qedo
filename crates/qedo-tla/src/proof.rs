//! Reads theorems and their proofs. TLC does not check proofs, so they are dropped, but only
//! reading one shows where it ends.

use crate::ast::Expr;
use crate::lexer::{Level, Step, Tok};
use crate::parser::{Parser, Result, NESTING};
use qedo_core::diagnostic::Diagnostic;

impl Parser<'_> {
    /// An expression, or `ASSUME … PROVE …`, for which it returns `None`.
    pub fn statement(&mut self) -> Result<Option<Expr>> {
        if self.is("ASSUME") || self.is("[]ASSUME") {
            self.sequent()?;
            return Ok(None);
        }
        self.expr().map(Some)
    }

    /// `ASSUME …, NEW x PROVE …`. One inside another may have a label.
    fn sequent(&mut self) -> Result<()> {
        self.deeper(NESTING, |p| {
            if p.is_ahead(1, "::") {
                p.name()?;
                p.next();
            }
            p.next();
            p.comma_list(|p| {
                let at = if p.is_ahead(1, "::") { 2 } else { 0 };
                if p.is_ahead(at, "ASSUME") || p.is_ahead(at, "[]ASSUME") {
                    p.sequent()
                } else if p.is_new_symbol() {
                    p.new_symbol()
                } else {
                    p.expr().map(drop)
                }
            })?;
            if !p.eat("[]PROVE") {
                p.expect("PROVE")?;
            }
            p.expr().map(drop)
        })
    }

    fn is_new_symbol(&self) -> bool {
        matches!(
            self.peek(),
            Tok::Word("NEW" | "CONSTANT" | "VARIABLE" | "STATE" | "ACTION" | "TEMPORAL")
        )
    }

    /// `NEW x \in S`, `NEW VARIABLE v`, `STATE P(_)`.
    fn new_symbol(&mut self) -> Result<()> {
        self.eat("NEW");
        if self.eat("VARIABLE") {
            return self.name().map(drop);
        }
        if self.eat("STATE") || self.eat("ACTION") || self.eat("TEMPORAL") {
            return self.declaration().map(drop);
        }
        self.eat("CONSTANT");
        let plain = *self.peek() == Tok::Name && !self.is_ahead(1, "(");
        self.declaration()?;
        if plain && self.eat_in() {
            self.expr()?;
        }
        Ok(())
    }

    /// Whether the next token starts a proof below the current one.
    pub fn begins_proof(&self) -> bool {
        let level = self.levels.last();
        match self.peek() {
            Tok::Word("BY" | "PROOF" | "OBVIOUS" | "OMITTED") => true,
            Tok::Step(step) => match step.level {
                Level::Same => level.is_none(),
                Level::Deeper => true,
                Level::Number(number) => match level {
                    None => true,
                    Some(level) => level.is_some_and(|level| number > level),
                },
            },
            _ => false,
        }
    }

    pub fn proof(&mut self) -> Result<()> {
        self.deeper(NESTING, |p| {
            p.levels.push(None);
            let uses = p.uses.len();
            let result = p.proof_body();
            // Modules that only a proof uses may be missing.
            p.uses.truncate(uses);
            p.levels.pop();
            result
        })
    }

    fn proof_body(&mut self) -> Result<()> {
        if self.is("BY") || self.is_ahead(1, "BY") {
            self.eat("PROOF");
            return self.facts();
        }
        self.eat("PROOF");
        if self.eat("OBVIOUS") || self.eat("OMITTED") {
            return Ok(());
        }
        loop {
            let last = self.is_ahead(1, "QED");
            let proved = self.step(last)?;
            if self.begins_proof() {
                if !proved {
                    return Err(Diagnostic::error(
                        self.span(),
                        "the step before this proof takes no proof",
                    ));
                }
                self.proof()?;
            }
            if last {
                return Ok(());
            }
        }
    }

    /// One step without its proof. Returns whether it may have one.
    fn step(&mut self, last: bool) -> Result<bool> {
        let Tok::Step(step) = *self.peek() else {
            return Err(self
                .expected("a step such as `<1>2.`")
                .with_help("a proof that has steps ends with a `QED` step"));
        };
        if !self.fits(step) {
            return Err(Diagnostic::error(
                self.span(),
                "this step's level does not fit the steps before it",
            ));
        }
        self.next();
        if last {
            self.next();
            return Ok(true);
        }
        match self.peek() {
            Tok::Word("USE" | "HIDE") => self.facts()?,
            Tok::Word("INSTANCE") => drop(self.instance()?),
            _ if self.defines_ahead(0) || self.is("DEFINE") => {
                self.eat("DEFINE");
                self.definition()?;
                while self.defines_ahead(0) || self.is("LOCAL") {
                    self.definition()?;
                }
            }
            Tok::Word("HAVE") => {
                self.next();
                self.expr()?;
            }
            Tok::Word("TAKE") => {
                self.next();
                if self.is_bound() {
                    self.bounds()?;
                } else {
                    self.names()?;
                }
            }
            Tok::Word("WITNESS") => {
                self.next();
                self.comma_list(Self::expr)?;
            }
            Tok::Word("PICK") => {
                self.next();
                self.variables()?;
                self.expect(":")?;
                self.expr()?;
                return Ok(true);
            }
            Tok::Word("CASE") => {
                self.next();
                self.expr()?;
                return Ok(true);
            }
            _ => {
                self.eat("SUFFICES");
                self.statement()?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a step may stand here, by its level. The first step sets the level.
    fn fits(&mut self, step: Step) -> bool {
        let depth = self.levels.len();
        let above = match depth {
            0 | 1 => None,
            _ => self.levels[depth - 2],
        };
        let Some(level) = self.levels.last_mut() else {
            return false;
        };
        let below = above.map_or(0, |above| above.saturating_add(1));
        match (step.level, *level) {
            (Level::Same, Some(_)) => true,
            (Level::Deeper, Some(_)) => false,
            (Level::Same | Level::Deeper, None) => {
                *level = Some(below);
                true
            }
            (Level::Number(number), Some(level)) => number == level,
            (Level::Number(number), None) => {
                *level = Some(number);
                number >= below
            }
        }
    }

    /// `BY a, MODULE M DEF b`, `USE …` or `HIDE …`.
    pub fn facts(&mut self) -> Result<()> {
        let hide = self.is("HIDE");
        self.next();
        if !hide {
            self.eat("ONLY");
        }
        let fact = |p: &mut Self| {
            if p.eat("MODULE") {
                p.name().map(drop)
            } else {
                p.expr().map(drop)
            }
        };
        if self.starts_fact() {
            self.comma_list(fact)?;
        }
        if self.eat("DEF") {
            self.comma_list(fact)?;
        }
        Ok(())
    }

    /// Whether facts follow, and not `DEF` or the end of this proof.
    fn starts_fact(&self) -> bool {
        self.is("MODULE") || self.starts_operand()
    }
}
