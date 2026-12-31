//! Backend and column-proof sections.
use super::*;
use col::{Arg, Step};

fn goal(out: &mut Sink, layout: &Layout, g: Goal) {
    out.nat(matches!(g, Goal::Sorted(_)) as usize);
    out.nat(layout.id(g.col()));
}

impl partition::Job {
    pub(super) fn emit(&self, out: &mut Sink, layout: &Layout, cfg: &BackendConfig) {
        use partition::Mode::*;

        out.nat(cfg.rows);
        out.nat(cfg.budget);
        out.nat(cfg.packet_bits);
        out.nat(cfg.factor);
        out.nat(cfg.compress);
        out.nat(cfg.verbose as usize);

        // Column IDs in backend node order. Expand Data, except
        // for loads where we just need the root of the expansion.
        out.nat(
            self.columns
                .iter()
                .map(|&(c, m)| if matches!(m, Load(_)) { 1 } else { layout.range(c).len() })
                .sum(),
        );
        for &(c, m) in &self.columns {
            if matches!(m, Load(_)) {
                out.nat(layout.id(c));
            } else {
                for i in layout.range(c) {
                    out.nat(i);
                }
            }
        }

        let loads = || self.columns.iter().filter(|(_, m)| matches!(m, Load(_)));
        let saves = || self.columns.iter().filter(|(_, m)| *m == Save);
        out.nat(loads().count());
        for &(c, _) in loads() {
            out.nat(layout.id(c));
        }
        out.nat(saves().count());
        for &(c, _) in saves() {
            out.nat(layout.id(c));
        }
        out.nat(self.goals.len());
        for &g in &self.goals {
            goal(out, layout, g);
        }
    }
}

impl Compiled {
    pub(super) fn columns(&self, out: &mut Sink, layout: &Layout) {
        let index: HashMap<_, _> = self.proofs.iter().copied().zip(0..).collect();
        let mut refs = vec![0usize; index.len()];
        for &(_, p) in &self.goals {
            refs[index[&p]] += 1;
        }
        for p in &self.proofs {
            for_deps(&p.step(), |q| refs[index[&q]] += 1);
        }

        out.nat(self.proofs.len());
        let mut sizes = Vec::with_capacity(self.proofs.len());
        for p in &self.proofs {
            let step = p.step();
            let mut size = 1usize;
            for_deps(&step, |q| size = size.saturating_add(sizes[index[&q]]));
            let alias = !matches!(step, Step::Run(_) | Step::Call(..))
                && (size >= 256 || size >= 12 && size.saturating_mul(refs[sizes.len()]) >= 128);
            sizes.push(if alias { 0 } else { size });

            out.nat(alias as usize);
            match step {
                Step::Run(g) => {
                    out.nat(0);
                    goal(out, layout, g);
                }
                Step::Call(name, args) => {
                    out.nat(1);
                    out.string(&name);
                    out.nat(args.len());
                    for a in args {
                        match a {
                            Arg::Nat(n) => {
                                out.nat(0);
                                out.nat(n);
                            }
                            Arg::Large(v) => {
                                out.nat(1);
                                out.big(v.words());
                            }
                            Arg::Col(c) => {
                                out.nat(2);
                                out.nat(layout.id(c));
                            }
                            Arg::Pr(q) => {
                                out.nat(3);
                                out.nat(index[&q]);
                            }
                            Arg::TrueRefl => out.nat(4),
                        }
                    }
                }
                Step::AsSame(a, b, q) => {
                    out.nat(3);
                    out.nat(layout.id(a));
                    out.nat(layout.id(b));
                    out.nat(index[&q]);
                }
                Step::AsGoal(g, q) => {
                    out.nat(4);
                    goal(out, layout, g);
                    out.nat(index[&q]);
                }
            }
        }

        out.nat(self.goals.len());
        for &(g, p) in &self.goals {
            goal(out, layout, g);
            out.nat(index[&p]);
        }
    }
}

fn for_deps(step: &Step, mut f: impl FnMut(col::Proof)) {
    match step {
        Step::Run(_) => {}
        Step::Call(_, args) => {
            for a in args {
                if let Arg::Pr(q) = a {
                    f(*q);
                }
            }
        }
        Step::AsSame(_, _, q) | Step::AsGoal(_, q) => f(*q),
    }
}
