//! Persistent relation at the root link of each lane.
//!
//! `s.invoke_at(a,"E.RootBan")` cites losses: atom E.Pair on
//! (standard root link, x, d, y). Contract: x,y alive in the lane,
//! and gap allowed by zones and identity at gap zero; persistent
//! relation excludes that pair. Rank strictly higher than last
//! relation update. This also works via a default hook that projects
//! from any link of that spine to its root.
//!
//! Full retro: three negative claims (BANS), on disjoint losses. Tokens
//! x,d,y packed (in order starting at the low end), valid for active loss;
//! rank = stamp when atlas pair excluded. Does *not* cover symbol losses
//! (including those simultaneous with a relation update).
//!
//! Compact tokens private. Citation by opaque dynamic negatives;
//! index computed from atom key alone.

use super::*;
use crate::band_claims::Pack;
use std::sync::Arc;

pub const BANS: [&str; 3] = ["E.Root.Ang", "E.Root.Star", "E.Root.Both"];

pub mod adj;
mod claiming;
mod star;

#[derive(Default)]
pub(super) struct Logs {
    star: star::Logs,
    life: Arc<Life>,
}
dump_impl!(Logs, star, life);

pub(super) fn register<'a>(
    p: &mut Pack<'a>,
    f: &'a EdgeData,
    i: &'a crate::relational_rules::Instance,
) {
    star::register(p, f, i);
    claiming::install(p, f);

    adj::register(p, f, i);
}

impl Solver {
    pub(super) fn star(&mut self) {
        let stamp = self.clock.tick();
        let old: Vec<_> =
            self.net.ls.iter().map(|l| Some(l.rel.as_ref().unwrap().clone())).collect();
        star::solve(&mut self.net.ls, stamp, &mut self.log.root.star);
        self.log.root.remember(stamp, None, &self.net.ls, old);
    }
}

dump_impl!(EdgeData, frontier, wants, play, tape, pin, root);

// Triangle tables of death times, on the domains of rays surviving the
// first R update. A pair-death is recorded only between two rays surviving
// that whole update. Rays themselves only disappear; so these deaths
// suffice to reconstruct relations between those still living.

#[derive(Default)]
struct Life {
    // stamp and reason tag.
    steps: Vec<(Stamp, Option<u32>)>,
    // y (atlas) -> sp, persistent local index
    index: Vec<(I, I)>,
    times: Vec<Times>,
}
const OUT: (I, I) = (I::MAX, I::MAX);

#[derive(Default)]
struct Times(Vec<[u16; 3]>);
const LIVE: u16 = u16::MAX;

dump_impl!(Life, steps, index, times);

impl Dump for Arc<Life> {
    fn dump(&self, w: &mut impl std::io::Write) {
        self.as_ref().dump(w);
    }

    fn undump(r: &mut impl std::io::Read) -> Self {
        Arc::new(Life::undump(r))
    }
}

impl Dump for Times {
    fn dump(&self, w: &mut impl std::io::Write) {
        self.0.len().dump(w);
        for run in self.0.chunk_by(|x, y| x == y) {
            small(run.len()).dump(w);
            run[0].dump(w);
        }
    }
    fn undump(r: &mut impl std::io::Read) -> Self {
        let n = I::undump(r);
        let mut v = Vec::with_capacity(n);
        while v.len() < n {
            let len = u32::undump(r) as I;
            v.resize(v.len() + len, Dump::undump(r));
        }
        Times(v)
    }
}

// Row offsets
fn tri(i: I) -> I {
    i * (i + 1) / 2
}

impl Times {
    fn update(&mut self, step: u16, ix: &[I], now: &Relation, old: Option<&Relation>) {
        assert_eq!(old.is_none(), step == 0);
        let set = if old.is_none() {
            self.0.resize(tri(now.n), [0; 3]);
            LIVE
        } else {
            step
        };
        for (j, batch) in now.batch.iter().enumerate() {
            // Sweep rows in lower triangle i >= column (smaller ix)
            for i in j * B..now.n {
                for k in 0..3 {
                    let mut delta = batch[i][k];
                    if let Some(r) = old {
                        delta = delta ^ r.batch[j][i][k];
                    }
                    if !delta.any() {
                        continue;
                    }
                    for bit in delta.iter() {
                        let y = j * B + bit;
                        if y > i {
                            break;
                        }
                        self.0[tri(ix[i]) + ix[y]][k] = set;
                    }
                }
            }
        }
    }
}

impl Logs {
    /// Install an update. Call with old and new relations aligned to surviving rays.
    pub(super) fn remember(
        &mut self,
        stamp: Stamp,
        pin: Option<u32>,
        ls: &[LaneX],
        old: Vec<Option<Relation>>,
    ) {
        let l = Arc::get_mut(&mut self.life).unwrap();
        let step = short(l.steps.len());
        assert!(step < LIVE);
        l.steps.push((stamp, pin));
        if step == 0 {
            for lane in ls {
                l.times.push(Times::default());
                for (i, &x) in lane.ids.iter().enumerate() {
                    assert!(x >= l.index.len());
                    l.index.resize(x, OUT);
                    l.index.push((lane.id, i));
                }
            }
        }
        par(
            &mut l.times,
            || (),
            |_, j, t| {
                let ix: Vec<_> = ls[j].ids.iter().map(|&x| l.index[x].1).collect();
                t.update(step, &ix, ls[j].rel.as_ref().unwrap(), old[j].as_ref());
            },
        );
    }
}

impl EdgeData {
    pub(super) fn pair_birth(&self, x: I, d: I, y: I) -> Option<Stamp> {
        let l = &self.root.life;
        l.death(x, d, y).map(|(_, i)| l.steps[i].0)
    }

    pub(super) fn root_steps(&self, before: Stamp) -> I {
        self.root.life.steps.partition_point(|x| x.0 < before)
    }

    /// Replay intersection with prior root relation on still living rays
    /// (specified by global ids in increasing order). `rel` assumed symmetric.
    pub fn cut_root(&self, before: Stamp, sp: I, ids: &[I], rel: &mut Relation) {
        let l = &self.root.life;
        let n = l.steps.partition_point(|x| x.0 < before);
        if n == 0 {
            return;
        }

        let ix: Vec<_> = ids.iter().map(|&x| l.index[x].1).collect();
        let t = &l.times[sp].0;
        for (j, batch) in rel.batch.iter_mut().enumerate() {
            for i in j * B..rel.n {
                for k in 0..3 {
                    let xs = batch[i][k];
                    for bit in xs.iter() {
                        let y = j * B + bit;
                        if y > i {
                            break;
                        }
                        if t[tri(ix[i]) + ix[y]][k] < short(n) {
                            batch[i][k].del(bit);
                        }
                    }
                }
            }
        }
        rel.meet();
    }
}

#[derive(Clone, Copy)]
enum Cause {
    Angular,
    Star,
    Both(I, I),
}

fn cause(tag: Option<u32>) -> Cause {
    match tag {
        None => Cause::Star,
        Some(x) if x >> 31 == 0 => Cause::Angular, // first Pin job
        Some(x) => {
            let v = x as I & ((1 << 31) - 1);
            Cause::Both(v / 2, v % 2)
        }
    }
}

impl EdgeData {
    /// Both updates by stamp: epoch and side.
    pub fn both_times(&self) -> impl Iterator<Item = (Stamp, I, I)> + '_ {
        self.root.life.steps.iter().filter_map(|&(t, x)| {
            if let Cause::Both(e, r) = cause(x) { Some((t, e, r)) } else { None }
        })
    }
}
