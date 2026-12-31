use super::*;

const RAY: usize = 18;
const TURN: usize = 24;
const TURN_WIDTH: usize = RAY + 1 + 7 + 1 + 11 + 1 + RAY + TURN;

struct Turns {
    turns: Column,
    pos: Vec<usize>,
    steps: Column,
    starts: Vec<usize>,
    degree: usize,
}

fn turns(history: &History) -> Turns {
    // Active (ray, side) indices.
    let mut active = Vec::new();
    for v in &history.votes {
        for lane in &v.lanes {
            for (r, loss) in lane.half.iter().enumerate() {
                for (_, list) in loss {
                    for &y in list {
                        let i = 2 * (y as usize) + r;
                        if i >= active.len() {
                            active.resize(i + 1, false);
                        }
                        active[i] = true;
                    }
                }
            }
        }
    }

    let mut t = Turns {
        turns: Column::new(TURN_WIDTH),
        pos: vec![],
        steps: Column::new(BAR + RAY),
        starts: vec![0; active.len()],
        degree: 0,
    };
    if active.is_empty() {
        return t;
    }

    // Group occurrences by source endpoint.
    let mut sources = vec![vec![]; active.len()];
    for sq in 0..source().sel.len() {
        for e in incidences(sq) {
            for r in 0..2 {
                let i = 2 * e.ray + r;
                if i < active.len() && active[i] {
                    sources[i].push((sq, e));
                }
            }
        }
    }
    for (i, src) in sources.iter().enumerate() {
        if !src.is_empty() {
            t.add(i, src);
        }
    }
    t
}

impl Turns {
    fn add(&mut self, index: usize, src: &[(usize, &'static solve::Incidence)]) {
        let (y, r) = (index / 2, index % 2);
        let mut alts = vec![];
        for (j, &(sq, e)) in src.iter().enumerate() {
            let own = e.bar[r];
            if self.pos.len() <= own {
                self.pos.resize(own + 1, 0);
            }
            self.pos[own] = j;
            let mut v = vec![];
            for f in incidences(sq) {
                for r2 in 0..2 {
                    if f.u[r2] == e.u[r] && f.bar[r2] != own {
                        let g = e.g[r].mul(f.g[r2].inv());
                        let cross = f.u[1 - r2] != e.u[1 - r];
                        v.push(((cross, f.id, r2, g.0), f.ray, f.bar[r2]));
                    }
                }
            }
            // This order matches alternatives into turns.
            v.sort_unstable();
            alts.push(v);
        }

        self.starts[index] = self.turns.len();
        let n = alts[0].len();
        assert!(alts.iter().all(|a| a.len() == n));
        self.degree = self.degree.max(n);

        // Mild preference for small destination rays, in hope of
        // sharing blockers between different vote losses.
        let mut order: Vec<_> = (0..n).collect();
        order.sort_by_key(|&i| (alts.iter().map(|a| a[i].1).min(), alts[0][i].0.2));

        for i in order {
            let (head, z, _) = alts[0][i];
            let (_, sp, r2, g) = head;
            let offset = self.steps.len();
            let mut fixed = true;
            for a in &alts {
                let (h, ray, bar) = a[i];
                assert_eq!(h, head);
                fixed &= ray == z;
                self.steps.push(&Bv::pack(&[Bv::new(BAR, bar), Bv::new(RAY, ray)]));
            }
            self.turns.push(&Bv::pack(&[
                Bv::new(RAY, y),
                Bv::new(1, r),
                Bv::new(7, sp),
                Bv::new(1, r2),
                Bv::new(11, g),
                Bv::bool(fixed),
                Bv::new(RAY, z),
                Bv::new(TURN, offset),
            ]));
        }
    }
}

fn numbers(w: usize, v: &[usize]) -> Table {
    Table::lit(Column::from_fn(w, v.len(), |i| Bv::new(w, v[i])))
}

pub(in crate::geometry::band::square) fn dictionary(
    history: &History,
    args: &mut crate::relational_rules::Args,
) {
    let t = turns(history);
    args.scalars.insert("turnCount".into(), Tm::nat(TURN, t.turns.len()));
    args.tables.insert("turnTable".into(), Table::lit(t.turns));
    args.tables.insert("turnPos".into(), numbers(6, &t.pos));
    args.tables.insert("turnSteps".into(), Table::lit(t.steps));
}

#[derive(Clone, Copy)]
pub(super) struct Navigation {
    starts: Table,
    degree: usize,
}

impl Navigation {
    pub fn new(history: &History) -> Self {
        let t = turns(history);
        Self { starts: numbers(TURN, &t.starts), degree: t.degree }
    }

    /// Loss via H vote.
    pub fn proof(self, s: &mut Session, play: Tm) {
        let c = s.call(s.root(), "Sq.edge_through", play);
        s.scan(c.witness);
        let through = c.atoms[0];
        s.cite_ledger(c.atoms[1], ANY);
        s.cite_ledger(c.atoms[2], ONE);

        // Every relevant turn is among these consecutive plays.
        // Extraneous ones are fine: each rule checks applicability.
        let y = through.key().extract(0, RAY);
        let r = through.key().extract(RAY, 1);
        let base = self.starts.row(y.app(r));
        for i in 0..self.degree {
            let turn = if i == 0 { base } else { base.add(Tm::nat(TURN, i)) };
            let step = s.call(through, "Sq.turn_through", turn);
            s.memo(step.atoms[0], "E.NoPort");
            s.memo(step.atoms[1], "E.MemoSym");
            s.memo(step.atoms[2], "E.MemoSym");
        }
    }
}
