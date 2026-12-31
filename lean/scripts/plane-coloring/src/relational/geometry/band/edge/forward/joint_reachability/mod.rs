//! Joint reachability: edge sweep joint-reachability clause certificate for symbol losses.

use super::register::{CODE, CTX, LINK, SP, Y};
use super::*;
use crate::band_claims::{Claim, Pack};
use crate::relational_algebra::{Bv, Column, Table, Tm};

mod dynamic; // Cv.A
mod fixed; // Cv.B
mod learn;
mod master;
mod mu;
mod optimizer;

type Label = (usize, usize); // (ray,anchor-relative gap d)

/// IR result. Ranks=stamp−1. Jobs chronological demanded losses.
#[derive(Clone)]
struct Clause {
    sp: usize,
    y: usize,
    rank: u32,
    outlets: Vec<Label>,
    blockers: Vec<Label>,
    /// Boolean state cut, on packed JKey. Default bits by cells (key>>16), and flips.
    phi: (u64, Vec<u32>),
}

#[derive(Clone, Copy)]
struct Job {
    rank: u32,
    k: L,
    c: usize, // clause index
}

struct IR {
    clauses: Vec<Clause>,
    jobs: Vec<Job>,
}

/// Clause API common to all compact proofs
#[derive(Clone, Copy)]
struct Cl {
    w: usize, // clause-width
    n: usize, // #clauses
    fields: Table,
    profile: dynamic::Profile,
}

impl Cl {
    fn valid(self, c: Tm) -> Tm {
        c.below(self.n)
    }
    fn sp(self, c: Tm) -> Tm {
        self.fields.row(c).resize(SP)
    }
    fn y(self, c: Tm) -> Tm {
        self.fields.row(c).extract(SP, Y)
    }
    fn rank(self, c: Tm) -> Tm {
        self.fields.row(c).extract(SP + Y, RANK_W)
    }

    fn outlet(self, c: Tm, x: Tm, d: Tm) -> Tm {
        Tm::any(&self.profile.tests(c, x, d))
    }
}

/// Job API compact proofs where token is ledger loss token
#[derive(Clone, Copy)]
struct Jobs {
    w: usize, // job-width
    n: usize,
    cols: Table,
    ranks: Table,
}

impl Jobs {
    fn valid(self, j: Tm) -> Tm {
        j.below(self.n)
    }
    fn k(self, j: Tm) -> Tm {
        self.cols.row(j).resize(LINK)
    }
    fn c(self, j: Tm) -> Tm {
        let x = self.cols.row(j);
        x.extract(LINK, x.w() - LINK)
    }
}

type Reply = Vec<(String, Column)>;

/// Full Pack handler on Joint reachability losses at a given stamp
fn retro(pack: &Pack, k: &BandData, i: &crate::relational_rules::Instance, ir: &IR) -> Reply {
    let mut reply = dynamic::retro(pack, k, i, ir);
    root_retro(ir, &mut reply); // AWL + blockers
    reply
}

/// Compact pack
fn compact<'a>(
    p: &mut Pack<'a>,
    k: &'a BandData,
    i: &'a crate::relational_rules::Instance,
    cl: Cl,
    jobs: Jobs,
    ir: &IR,
) {
    dynamic::register(p, k, i, cl, jobs, ir); // Cv.A
    // -> impl Fn(Tm,Tm)->Tm + Copy + 'static [use<>]
    let phi = fixed::register(p, k, i, cl, ir);
    mu::register(p, jobs.c(Tm::var(jobs.w, 1)), phi);
    // ledger build calls mu::finish(s:&mut Session,j:Tm)
}

fn lit(w: I, x: u128) -> Bv {
    Bv::from_fn(w, |i| (x >> (64 * i)) as u64)
}

impl IR {
    fn tables(
        &self,
        support: &crate::band_claims::Demand,
        i: &crate::relational_rules::Instance,
    ) -> (Cl, Jobs) {
        let n = self.clauses.len();
        let w = crate::relational_algebra::bits(n);
        let bw = SP + Y + RANK_W;
        let fields = Table::lit(Column::from_fn(bw, n, |i| {
            let c = &self.clauses[i];
            Bv::new(bw, c.sp | c.y << SP | (c.rank as I) << (SP + Y))
        }));
        let cl = Cl { w, n, fields, profile: dynamic::profile(self, w, support, i) };
        let n = self.jobs.len();
        let ranks =
            Table::lit(Column::from_fn(RANK_W, n, |j| Bv::new(RANK_W, self.jobs[j].rank as I)));
        let cols = Table::lit(Column::from_fn(w + LINK, n, |j| {
            let job = &self.jobs[j];
            Bv::new(w, job.c).app(&lit(LINK, job.k.pack()))
        }));
        (cl, Jobs { w: crate::relational_algebra::bits(n), n, cols, ranks })
    }
}

fn static_block(sp: I, y: I, d: I, x: I) -> bool {
    let (a, b) = (rays()[y], rays()[x]);
    (0..2).any(|j| !source().pair[book().sp[sp][j].t][a.q[j]][d].get(b.q[j]))
}

fn root_retro(ir: &IR, reply: &mut Reply) {
    const SPEC: I = SP + RANK_W;
    const PAIR: I = Y + 4 + Y;
    let mut spec = vec![];
    let mut tokens = vec![];
    for c in &ir.clauses {
        spec.push(c.sp | (c.rank as I) << SP);
        for &(x, d) in &c.blockers {
            if !static_block(c.sp, c.y, d, x) {
                tokens.push(c.y | d << Y | x << (Y + 4));
            }
        }
    }

    unique(&mut spec);
    unique(&mut tokens);
    reply.push(("E.AWL".into(), Column::from_fn(SPEC, spec.len(), |j| Bv::new(SPEC, spec[j]))));
    for dest in root::BANS {
        reply
            .push((dest.into(), Column::from_fn(PAIR, tokens.len(), |j| Bv::new(PAIR, tokens[j]))));
    }
}

const LOSS: &str = "Cv.Loss";

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    k: &'a BandData,
    i: &'a crate::relational_rules::Instance,
) {
    let f: &EdgeData = &k.edge;
    let n: I = angular::convoy_losses(f).map(|r| r.losses.len()).sum();
    if n == 0 {
        return;
    }
    let full = p.prev().is_none();
    // Reason log in token (=job) order.
    p.lazy_reason(
        super::register::SYM,
        LOSS,
        n,
        move |ids| {
            let len = ids.map_or(n, |xs| xs.len());
            let mut keys = Column::with_capacity(CODE + Y, len);
            let mut ranks = Column::with_capacity(RANK_W, len);
            let mut it = ids.unwrap_or(&[]).iter().copied();
            let mut want = it.next();
            let mut tok = 0;
            for r in angular::convoy_losses(f) {
                for &y in r.losses {
                    if full || want == Some(tok) {
                        keys.push(&lit(CODE + Y, r.k.pack() | (y as u128) << CODE));
                        ranks.push(&Bv::new(RANK_W, r.stamp));
                        want = it.next();
                    }
                    tok += 1;
                }
            }
            crate::band_claims::Log {
                keys,
                ranks,
                payload: Column::from_fn(0, len, |_| Bv::zero(0)),
            }
        },
        move |s, _| {
            if !full {
                mu::finish(s, s.ix())
            }
        },
    );

    if let Some(d) = p.prev() {
        if d.len(LOSS) == 0 {
            return;
        }
        let tokens: Vec<_> = d
            .sorted(LOSS, crate::relational_algebra::bits(n))
            .iter()
            .map(|x| x.to_usize())
            .collect();
        let ir = IR::master(f).subset(&tokens);
        let (cl, jobs) = ir.tables(d, i);
        compact(p, k, i, cl, jobs, &ir);
    } else {
        let master = std::cell::OnceCell::new();
        p.custom(LOSS, move |pack, _, xs| {
            let mut tokens: Vec<_> = xs.iter().map(|x| x.to_usize()).collect();
            tokens.sort_unstable();
            let a = master.get_or_init(|| IR::master(f));
            retro(pack, k, i, &a.subset(&tokens))
        });
    }
}
