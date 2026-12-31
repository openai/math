//! Aggregate Claim proof.
//!
//! No enumeration of assignments. Unary checks see only proof nodes.
//! E-graph reasoning is used to reflect coverage of fields into logical
//! implications instantiated at the actual assignment. For the split
//! literal we also have a scalar lemma (the MASK rule).

use super::*;

impl Data {
    fn pick(self, values: &Fields<Tm>) -> Tm {
        let mut x = values[SMALL - 1];
        for i in (0..SMALL - 1).rev() {
            x = self.pivot_is(i).mux(values[i], x);
        }
        x
    }
    fn valid_pivot(self) -> Tm {
        Tm::any(&from_fn::<_, SMALL, _>(|i| self.pivot_is(i)))
    }
}

#[derive(Clone, Copy)]
struct Coverage {
    mask: Tm,
    value: Tm,
}

impl Coverage {
    fn new(parent: Data, child: Data) -> Self {
        Self { mask: child.mask, value: parent.pick(&child.fields) }
    }
    fn wildcard(self) -> Tm {
        self.value.eqb(Tm::ones(self.value.w()))
    }
    fn cover(self) -> Tm {
        self.wildcard().mux(self.mask, Tm::nat(128, 1).shl(self.value))
    }
    // Mirrors Resolution.Hit
    fn hit(self, x: Tm) -> Tm {
        let w = self.wildcard();
        w.or(x.eqb(self.value)).and(w.not().or(bit(self.mask, x).eqb(Tm::bool(true))))
    }
}

#[derive(Clone, Copy)]
struct Step {
    parent: Data,
    id: [Tm; 2],
    child: [Data; 2],
}
impl Step {
    fn sides(self) -> [Coverage; 2] {
        self.child.map(|c| Coverage::new(self.parent, c))
    }
    fn play(self, actual: &Fields<Tm>) -> Tm {
        let [l, r] = self.sides();
        Tm::pack(&[self.parent.pick(actual), self.parent.mask, l.mask, l.value, r.mask, r.value])
    }

    fn checks(self, cert: &Cert) -> Tm {
        let par = self.parent;
        let [l, r] = self.sides().map(Coverage::cover);

        let mut fs = vec![par.valid_pivot(), par.mask.and(l.or(r)).eqb(par.mask)];

        for (id, c) in self.id.into_iter().zip(self.child) {
            fs.extend([
                id.below(cert.n),
                par.rank.ult(c.rank).not(),
                c.fuel.ult(par.fuel),
                c.full().or(c.pivot.eqb(par.pivot).and(Coverage::new(par, c).wildcard())),
            ]);
            // Non-split literals must be preserved from each child to the parent
            for i in 0..=SQ {
                let test = c.literal(&par.fields, i);
                fs.push(if i < SMALL { par.pivot_is(i).or(test) } else { test });
            }
        }
        Tm::all(&fs)
    }

    // Assuming checks(), current guard, MASK rule and child citations
    fn prove(self, p: &mut Proof, actual: &Fields<Tm>) {
        let par = self.parent;
        let x = par.pick(actual);

        let test = par.full().or(bit(par.mask, x).eqb(Tm::bool(true)));
        refute(p, test.not(), |p| pivot_cases(p, par));

        let sides = self.sides().map(|s| s.hit(x));
        // Coverage lemma
        assert!(p.knows(Tm::any(&sides)));

        for (c, hit) in self.child.into_iter().zip(sides) {
            refute(p, hit, |p| {
                // Literals off the split: either omitted, or inherited
                // (possibly inheriting wildcard, also OK).
                for i in 0..=SQ {
                    refute(p, c.literal(actual, i).not(), |p| {
                        if i < SMALL {
                            // If this is the split, hit implies the literal.
                            refute(p, par.pivot_is(i), |_| {});
                        }
                    });
                }

                // Child mask condition: immediate if full. Otherwise, the
                // hit gives a set bit at x (literal wildcard), and child's
                // pivot agrees.
                refute(p, c.mask_hit(actual).not(), |p| pivot_cases(p, par));

                assert!(p.knows(c.hit(actual)));
                // Thus contradiction by child citation
            });
        }
        assert!(p.contradiction());
    }
}

fn refute(p: &mut Proof, g: Tm, f: impl FnOnce(&mut Proof)) {
    p.disprove::<()>(g, |p| {
        if !p.contradiction() {
            f(p);
        }
        assert!(p.contradiction());
        Ok(())
    })
    .unwrap();
}
fn pivot_cases(p: &mut Proof, row: Data) {
    for i in 0..SMALL {
        refute(p, row.pivot_is(i), |_| {});
    }
}

impl Cert {
    fn bin_n(&self) -> usize {
        self.children[0].n()
    }

    fn step(&self, ix: Tm) -> Step {
        let id = self.children.map(|t| t.row(ix));
        Step { parent: self.data(ix.resize(bits(self.n))), id, child: id.map(|i| self.data(i)) }
    }

    pub(super) fn build(&self, s: &mut Session) {
        let ix = s.ix();

        if self.bin_n() > 0 {
            let t = self.step(ix.resize(bits(self.bin_n())));
            s.call(s.root(), MASK, t.play(&self.actual(s.key())));
            for (id, c) in t.id.into_iter().zip(t.child) {
                let a = s.call(s.root(), LESS, c.fuel).atoms[0];
                s.cite(a, CLAIM, id);
            }
        }

        if self.n > self.bin_n() {
            let a = s.call(s.root(), LESS, self.data(ix).for_leaf().fuel).atoms[0];
            for g in &*self.groups {
                if g.n == 0 {
                    continue;
                }
                let local = ix.sub(Tm::nat(ix.w(), g.off)).resize(bits(g.n));
                s.cite(a, g.name, local);
            }
        }
    }

    pub(super) fn prove(&self, b: &Builder) -> Thm {
        let hyps = b.query().hyps();
        let ix = b.ix();
        let mut p = Proof::new(&hyps);
        crate::joins::saturate(&mut p, &hyps);
        p.le_zero_left(ix);

        let n = self.bin_n();
        if n > 0 {
            refute(&mut p, ix.ult(Tm::nat(ix.w(), n)), |p| {
                // Binary resolution row.
                let i = p.bound(ix, n);
                p.check_at(n, i, &[], self.step(Tm::index(n)).checks(self));
                self.step(i).prove(p, &self.actual(b.key()));
            });
        }

        if self.n > n {
            // Leaf row. Invoke its group claim directly (same rank,
            // fuel strictly reduced).
            p.ult_self(b.rank());
            let r = self.data(Tm::index(self.n));
            p.check_at(self.n, ix, &[], r.for_leaf().fuel.ult(r.fuel));
            let groups: Vec<_> = self.groups.iter().copied().filter(|g| g.n > 0).collect();
            leaves(&mut p, ix, &groups);
        }

        assert!(p.contradiction());
        p.prove(Tm::bool(false))
    }
}

fn leaves(p: &mut Proof, ix: Tm, groups: &[Group]) {
    if let [g] = groups {
        p.local_index(ix, g.off, g.n);
        assert!(p.contradiction());
    } else {
        let (l, r) = groups.split_at(groups.len() / 2);
        let split = ix.ult(Tm::nat(ix.w(), r[0].off));
        p.cases::<()>(split, |p, left| {
            leaves(p, ix, if left { l } else { r });
            Ok(())
        })
        .unwrap();
    }
}
