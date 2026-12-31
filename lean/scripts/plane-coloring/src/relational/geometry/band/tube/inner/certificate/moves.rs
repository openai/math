//! Issuing new trials; common parts.

use super::*;
use resolution::{Fields, WIDTHS};

pub const REQ: I = 1 + 2 + 24 + 8 + 4;

/// Need corresponding to a Cell/Mark ticket.
pub fn req(ticket: Ticket, gap: u8) -> Bv {
    let (cell, u, m, z) = match ticket {
        Ticket::Cell(z) => (true, 0, 0, z),
        Ticket::Mark { u, m, .. } => (false, u, m, 0),
        _ => panic!("not a need"),
    };
    Bv::pack(&[Bv::bool(cell), bv(2, u as I), bv(24, m as I), bv(8, z as I), bv(4, gap as I)])
}

pub fn cell(r: Tm) -> Tm {
    r.resize(1)
}
pub fn corner(r: Tm) -> Tm {
    r.extract(1, 2)
}
pub fn gap(r: Tm) -> Tm {
    r.extract(35, 4)
}

/// Split on Cell vs one of four Mark corners. Also require a
/// witness condition in each Mark case.
pub fn cases(r: Tm, f: impl Fn(I) -> Tm) -> [Tm; 5] {
    from_fn(|i| {
        if i == 0 {
            cell(r)
        } else {
            let u = i - 1;
            cell(r).not().and(corner(r).eqb(idx(u))).and(f(u))
        }
    })
}

/// Initial cube, guaranteed before consulting refutation.
#[derive(Clone, Copy)]
pub struct Initial(pub Fields<Tm>);

impl Initial {
    pub fn new(sq: Tm, ports: [Tm; 4], tag: Tm) -> Self {
        let mut a = WIDTHS.map(Tm::ones);
        a[16] = sq;
        a[11..15].copy_from_slice(&ports);
        a[15] = tag;
        Self(a)
    }

    /// Base for AC moves: port literals inherited; tag provided.
    pub fn ac(d: Data, tag: Tm) -> Self {
        Self::new(d.square(), from_fn(|u| d.fields[11 + u]), tag)
    }

    /// Inclusion of a child cube, and rank conditions.
    /// μ-case: parent Trial with given fuel.
    pub fn check(self, c: &Cert, id: Tm, rank: Tm, fuel: Option<Tm>) -> Tm {
        let e = c.data(id);
        let literals: Fields<_> = from_fn(|i| e.literal(&self.0, i));
        Tm::all(&[
            id.below(c.n),
            match fuel {
                None => e.rank.ult(rank),
                Some(f) => le(e.rank, rank).and(e.fuel.ult(f)),
            },
            e.full(),
            Tm::all(&literals),
        ])
    }
}

/// Establish all child literals after such a check. The initial
/// literals are justified in the proof state: if value isn't a
/// wildcard, the actual value agrees. For example they can come
/// from the earlier trial (root in AC cases), with that implication
/// already in the hypotheses. Here, denying a child literal forces
/// a non-wildcard and an agreement; the e-graph closes the goal.
pub fn literals(p: &mut Proof, c: &Cert, id: Tm, trial: Atom) {
    let e = c.data(id);
    let a = c.actual(trial.key());
    for i in 0..WIDTHS.len() {
        let lit = e.literal(&a, i);
        if !p.knows(lit) {
            p.goal(lit, |p| assert!(p.contradiction(), "literal {i}"));
        }
    }
}

impl Tools<'_> {
    pub fn need_test(self, scene: Tm, r: Tm) -> Tm {
        self.field("T.needTest", &[scene, r])
    }
}
