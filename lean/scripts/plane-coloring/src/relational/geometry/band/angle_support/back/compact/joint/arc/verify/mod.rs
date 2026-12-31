//! Proof generation for the arc property.
//!
//! Suppose there's an actual arc against which the cut fails. Follow
//! one hypothetical arc through all the relations (the cursor).
//!
//! 1. Purely symbolic step: which requirement fails? Its positive
//!    bit must be set; certain allowances (masks computed directly
//!    from the cut) must all be absent at this arc.
//! 2. Reduce, via JWL and small geometry checks, to one page at one
//!    shape. The obligation (task × geometry × kind, without exact
//!    edge) is among our candidate rows.
//! 3. Check the assignment of packets. At this edge the packet has
//!    some waiver. Check that waived bits really preclude this
//!    counterexample (e.g., they're within one of the allowances).
//!
//! Using crate::joins::factor in dynamic mode; for semantics, see the plan
//! and Band claim docs. The resulting proof data must be checked in
//! Lean as usual.

use super::*;
use crate::joins::frame::Frame;
use crate::relational_algebra::Proof;

/// Kind, slots and cells.
#[derive(Clone, Copy)]
struct Mode {
    kind: Tm,
    x: Tm,
    slots: [Tm; 2],
    gaps: [Tm; 2],
    left: [Tm; 2],
    right: [Tm; 2],
}

impl Mode {
    fn seam(self) -> Tm {
        self.gaps[0].eqb(Tm::zero(GAP))
    }
    fn is(self, j: usize) -> Tm {
        self.kind.eqb(Tm::nat(2, j))
    }

    fn selected(self) -> Tm {
        let layer = |zg: [Tm; 2]| ksub(self.kind, zg[0], zg[1]);
        self.is(LEFT).mux(
            layer(self.left),
            self.is(RIGHT).mux(
                layer(self.right),
                self.is(EARLY).mux(
                    layer([self.slots[0], self.gaps[0]]),
                    layer([self.slots[1], self.gaps[1]]),
                ),
            ),
        )
    }
}

/// Logical labels are arguments to allowance masks.
#[derive(Clone, Copy)]
struct Allow {
    ptr: Tm,
    flip: Tm,
}

impl Allow {
    fn word(self, c: &Code, block: Tm) -> Tm {
        let w = c.word(self.ptr, block);
        self.flip.mux(w.not(), w)
    }

    fn full(self) -> Tm {
        self.ptr.eqb(Tm::nat(self.ptr.w(), 1)).and(self.flip.not())
    }
}

/// Candidate row: positive layer and geometry.
#[derive(Clone, Copy)]
struct Row {
    ix: Tm,
    mode: Mode,
    pos: Tm, // selected layer's pointer
}

impl Code {
    fn slot(&self, ix: Tm) -> Tm {
        self.d.at(self.sym(ix).extract(EDGE, RAY))
    }
    fn now(&self, ix: Tm) -> Tm {
        self.rank(ix).sub(Tm::nat(RANK_W, 1))
    }
}

impl Row {
    fn page(self, c: &Code) -> Tm {
        c.region(self.ix).app(self.mode.slots[0])
    }

    /// Always allow waiving on the selected label when outside the
    /// positive mask; additionally allow predecessor-red in a signature
    /// where the chosen requirement asks for missing predecessors.
    fn allow(self, c: &Code, j: usize) -> Allow {
        assert!(j < 4);
        let empty = Tm::zero(self.pos.w());
        let m = self.mode;
        let input = if j >= 2 {
            empty
        } else {
            let skip = m.seam().and(m.is(LEFT).or(m.is(RIGHT)));
            let [z, g] = if j == LEFT { m.left } else { m.right };
            let ptr = c.ptr(self.ix.app(ksub(Tm::nat(2, j ^ 1), z, g)));
            skip.mux(empty, ptr)
        };
        let flip = m.is(j);
        Allow { ptr: flip.mux(self.pos, input), flip }
    }
}

struct Cursor {
    row: Row,
    rays: [Tm; 2],
    labels: [Tm; 4],
    src: Tm,
}

/// Accessor of geometry list row.
struct Geometry {
    mode: [Table; 10],
    address: Table,
}

/// Arc proof.
struct Check<'a> {
    c: &'a Code,
    cur: Cursor,
    edge: Tm,
    geo: Geometry,
    plan: Proposal,
}

mod scan;
mod symbolic;
mod waivers;

pub(super) fn check(ctx: &Context, c: &Code, b: &Builder, e: &mut Engine) -> Step {
    let cur = symbolic::cursor(ctx.instance, c, b, e.proof());
    let edges = cur.expand(c, e)?;
    let geo = Geometry::new();
    let plan = propose::propose(ctx, b, c);
    let checker = Check { c, cur, edge: edges.frame().i(), geo, plan };

    checker.edges(e, &edges)?;
    let rows = checker.rows(e)?;
    checker.waivers(ctx, b, e, &rows)
}
