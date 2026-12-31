//! Compact proofs for joint serial sweeping.

use super::*;

mod adj;
pub use adj::{adj_base, adjacency};

use crate::joins::factor::{self, Step};

const SP: usize = 7;
const EDGE: usize = 109;
const RAY: usize = 18;
const GAP: usize = 4;

const PAIR: &str = "E.Pair";
const RWL: &str = "E.RWL";

fn d(i: &Instance, y: Tm) -> Tm {
    i.scalars["J.d"].at(&[y])
}

fn unpack_pair(k: Tm) -> (Tm, Tm, Tm) {
    (k.extract(EDGE, RAY), k.extract(EDGE + RAY, GAP), k.extract(EDGE + RAY + GAP, RAY))
}
fn ten() -> Tm {
    Tm::nat(GAP, 10)
}

const ARC: &str = "ang/E/JointArcs";
const SYM: usize = EDGE + RAY;

mod arc;
mod mu;
mod neg;
use arc::Code;

/// Cut masks.
#[derive(Default)]
struct Masks {
    /// code (leg.d,ray)
    left: Vec<u32>,
    right: Vec<u32>,
    /// code (fwd,state)
    red: Vec<u32>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Task {
    sym: Bv,
    rank: u32,
}

pub(super) struct Tasks(Vec<(Task, Masks)>);

/// Keep cuts independent by anchor and wave. Merge by union when replay
/// reports multiple: the Arc condition is monotone in predecessor-red,
/// and any demanded target/endpoint-red comes from at least one cut.
pub(super) fn take(logs: &mut Logs) -> Tasks {
    let mut all = BTreeMap::<Task, Masks>::new();
    let mut assign: [Vec<Task>; 2] = [vec![], vec![]];
    let jl = Why::PairJL;
    let jr = Why::PairJR;
    for w in [jl, jr, Why::JReach] {
        let Some(log) = logs.rows.get(&w) else {
            continue;
        };
        for (key, &rank) in log.key.iter().zip(&log.rank) {
            let extra = key.extract(SYM, key.w() - SYM).to_usize() as u32;
            let task =
                Task { sym: key.resize(SYM), rank: if w == Why::JReach { rank } else { rank - 1 } };

            let masks = all.entry(task.clone()).or_default();
            if w == Why::JReach {
                masks.red.push(extra);
            } else {
                if w == jl {
                    masks.left.push(extra);
                } else {
                    masks.right.push(extra);
                }
                assign[(w == jr) as usize].push(task);
            }
        }
    }
    logs.rows.remove(&Why::JReach);
    let tasks: Vec<_> = all.into_iter().collect();
    let width = bits(tasks.len());
    for (w, rows) in [jl, jr].into_iter().zip(assign) {
        if let Some(log) = logs.rows.get_mut(&w) {
            log.payload = Column::from_fn(width, rows.len(), |j| {
                let i = tasks.binary_search_by(|(k, _)| k.cmp(&rows[j])).unwrap();
                Bv::new(width, i)
            });
        }
    }
    Tasks(tasks)
}

pub(super) fn build(s: &mut Session, why: Why, index: Tm) {
    assert!(matches!(why, Why::PairJL | Why::PairJR));
    mu::pair(s, why == Why::PairJR, index);
}

pub(super) fn finish<'a>(
    pack: &mut Pack<'a>,
    archive: &dyn Archive,
    ctx: &Rc<Context<'a>>,
    tasks: Tasks,
) {
    if tasks.0.is_empty() {
        return;
    }
    eprintln!("joint tasks {}", tasks.0.len());
    let mut windows = vec![None; 1 << SP];
    for (t, _) in &tasks.0 {
        let s = t.sym.resize(SP).to_usize();
        let r = t.rank as Stamp - 1;
        let (lo, hi) = windows[s].get_or_insert((r, r));
        *lo = r.min(*lo);
        *hi = r.max(*hi);
    }
    let adj = archive.jwl(pack, ctx.instance, &windows);
    let cd = Rc::new(Code::new(ctx.instance, adj, tasks));
    let claim = mu::claims(pack, ctx.instance, cd.clone());
    {
        let ctx = ctx.clone();
        let cd = cd.clone();
        pack.add(ARC, claim, move |s| {
            let pairs = s.project(s.root(), "Cv.pairs");
            let sp = s.key().resize(SP);
            let index = s.rank().sub(Tm::nat(s.rank().w(), 1)).app(sp);
            s.cite(pairs[2], "E.JWL", index);
            neg::setup(&ctx, s, &pairs, &cd);
        });
    }
    let ctx = ctx.clone();
    pack.certify_with_dynamic(ARC, move |b| {
        factor::prove_dynamic(b.query(), |e| arc::prove(&ctx, &cd, b, e))
    });
}
