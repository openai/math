//! Serial cuts for edge angular jobs.
//!
//! Group the demanded SReach bans in each (column, stage, direction)
//! as a cut W: a set of states. Encode the states using tones in
//! spine frames (raw coordinates). Use the reachability rules for
//! this frame choice. On a challenge at a state in W, **if** the
//! challenge produced a predecessor, recursively that predecessor
//! cannot be in W (same rank, smaller μ). Thus the arc has to cross
//! the cut. We check that all potential crossing arcs are impossible,
//! via static constraints on rays and previous bans. This can take
//! less work than considering each state and its possible arcs.
//!
//! In particular, using raw coordinates makes it possible to share
//! cut computation and static pair filtering across many contexts.
//!
//! As elsewhere, untrusted; generates proof requests only, for the
//! fixed finite instances of this project.

use super::*;

mod collect;
mod crossing;
mod dynfinish;

const NAME: &str = "ang/E/SReach/Cut";
const PRED: &str = "E.SpineReach";

// Reach key low prefix: context, has-anchor, anchor, direction.
const K: usize = 109;
const XW: usize = 18;
const PREF: usize = K + 1 + XW + 1;

// Rest: state. Ignore last two tones.
fn tones(k: Tm) -> Tm {
    k.extract(PREF, 8)
}
fn cells(k: Tm) -> Tm {
    k.extract(PREF + 16, 9)
}

/// Cut dictionary: each cut, at a rank and for a fixed prefix,
/// has a shape. A shape is a set of states; more precisely, for
/// each cells value, a mask (set of tone pairs).
#[derive(Copy, Clone)]
pub(super) struct Cuts {
    cuts: Table,    // prefix, rank
    rw: usize,      // rank width
    shape: Table,   // indexed by cut
    slots: Table,   // shape, cells
    mask: Table,    // indexed by slot
    members: Table, // mask, tones
}

/// Proof token supplies all three indices.
#[derive(Copy, Clone)]
struct Id {
    cut: Tm,
    slot: Tm,
    member: Tm,
}

impl Id {
    fn pack(self) -> Tm {
        self.member.app(self.slot).app(self.cut)
    }
}

impl Cuts {
    fn width(self) -> usize {
        self.cuts.bits() + self.slots.bits() + self.members.bits()
    }

    fn split(self, t: Tm) -> Id {
        assert_eq!(t.w(), self.width());
        let (a, b) = (self.cuts.bits(), self.slots.bits());
        Id { cut: t.resize(a), slot: t.extract(a, b), member: t.extract(a + b, t.w() - a - b) }
    }

    fn fill(self, cut: Tm, k: Tm) -> Id {
        let slot = self.slots.rank(self.shape.row(cut).app(cells(k)));
        let member = self.members.rank(self.mask.row(slot).app(tones(k)));
        Id { cut, slot, member }
    }

    fn slot_hit(self, i: Id, k: Tm) -> Tm {
        let addr = self.shape.row(i.cut).app(cells(k));
        i.slot.below(self.slots.n()).and(self.slots.row(i.slot).eqb(addr))
    }

    fn claim(self, k: Tm) -> Claim {
        let i = self.split(Tm::var(self.width(), 1));
        let head = self.cuts.row(i.cut); // prefix high
        let addr = self.mask.row(i.slot).app(tones(k));
        let hit = i.member.below(self.members.n()).and(self.members.row(i.member).eqb(addr));
        Claim {
            pred: PRED.into(),
            ix_w: self.width(),
            rank: head.resize(self.rw),
            priority: 0,
            valid: i.cut.below(self.cuts.n()),
            guard: head
                .extract(self.rw, PREF)
                .eqb(k.resize(PREF))
                .and(self.slot_hit(i, k).and(hit)),
            effect: Tm::bool(false),
        }
    }

    pub(super) fn register<'a>(self, p: &mut Pack<'a>, ctx: Rc<Context<'a>>) {
        let z = ctx.instance.scalars["E.zone"].body;
        let claim = self.claim(p.schema().key(PRED));
        let cut = self.split(claim.ix()).cut;
        // Epoch of this spine's global Ban deaths strictly below the cut rank.
        let (epoch, time) = if let Some(death) = ctx.death {
            let mut times: Vec<_> = death.data().iter().map(|r| r.to_usize()).collect();
            let mut offset = 0;
            let spine_times: Vec<_> = crate::geometry::band::source()
                .rays()
                .into_iter()
                .map(|ys| {
                    let mut v = times[offset..offset + ys.len()].to_vec();
                    offset += ys.len();
                    v.push(0);
                    v.sort_unstable();
                    v.dedup();
                    v
                })
                .collect();
            assert_eq!(offset, times.len());
            times.push(0);
            times.sort_unstable();
            times.dedup();
            let tbl = Table::intern(Column::from_fn(self.rw, times.len(), |j| {
                Bv::new(self.rw, times[j])
            }));
            let keys = self.cuts.data();
            let labels = Table::lit(Column::from_fn(tbl.bits(), keys.len(), |j| {
                let key = keys.get(j);
                let r = key.resize(self.rw).to_usize();
                let spine = key.extract(self.rw, 7).to_usize();
                let v = &spine_times[spine];
                let t = v[v.partition_point(|&t| t < r) - 1];
                Bv::new(tbl.bits(), times.binary_search(&t).unwrap())
            }));
            (labels.row(cut), Some(tbl.row(labels.row(cut))))
        } else {
            (Tm::zero(0), None)
        };
        let instance = ctx.instance;
        let check = ctx.clone();
        p.add(NAME, claim, move |s| {
            let cut = self.split(s.ix()).cut;
            let arc = s.project(s.root(), "E.spine_step");
            let pred = arc[1];
            s.cite(pred, NAME, self.fill(cut, pred.key()).pack());

            let facts = s.project(arc[0], "E.serial_facts");
            if let Some(t) = time {
                s.cite(facts[0], "E.RWL", t.app(s.key().resize(7)));
            }
            ctx.boundary.direct(s, facts[0]);
            s.project(facts[0], "E.sym_facts");
            dynfinish::cite(self, &ctx, s, facts[0]);
            s.project(facts[1], "E.pair_facts");
            ctx.cite(s, facts[1], Pred::Pair);
        });
        p.certify_with_dynamic(NAME, move |b| {
            crate::joins::factor::prove_dynamic(b.query(), |e| {
                let (events, members) = crossing::show(e, b, self, z, epoch, instance)?;
                dynfinish::show(e, b, check.mask(), &events, &members)
            })
        });
    }

    /// Serial deletion: previous rank's cut should separate a
    /// reach state. Look up which cut to use by prefix and rank.
    pub(super) fn cite(self, s: &mut Session, a: Atom, dir: Tm) {
        let k = s.schema().key(PRED);
        let rank = Tm::var(self.rw, 2).sub(Tm::nat(self.rw, 1));
        let id = self.fill(self.cuts.rank(k.resize(PREF).app(rank)), k);
        let r = s.call(a, "E.spine_reach", dir).atoms[0];
        s.cite_dynamic(r, NAME, id.pack());
    }
}

pub(super) fn take(prefix: &str, sink: &mut Logs, p: &Pack) -> Option<Cuts> {
    if prefix != "E" {
        return None;
    }
    let log = sink.rows.remove(&Why::SReach)?;
    // No need to prove whitelists for side selectors.
    for task in &mut sink.tasks {
        task.sels.retain(|s| !matches!(s, boundary::Sel::Side(..)));
    }
    Some(collect::go(log, p))
}
