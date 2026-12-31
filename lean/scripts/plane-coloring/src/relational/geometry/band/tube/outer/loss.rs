//! Register ledger losses from each Tube phase.

use super::super::{hearing, solve::Phase};
use super::*;
use crate::band_claims::Log;
use crate::relational_algebra::Bv;
use square::solve::encode;

fn squares(f: &TubeData) -> (Log, Log) {
    let mut one = Log::new(ONE, RANK_W, 0);
    let mut two = Log::new(TWO, RANK_W, 0);
    for site in f.jobs() {
        let sq = site.job.data.sq;
        let base = Bv::pack(&[Bv::new(EPOCH, site.phase.snap.epoch), Bv::new(SQ, sq)]);
        let endpoint = |u: I, p: u32| {
            Bv::pack(&[
                Bv::new(CORNER, u),
                Bv::new(PORT, encode(site.job.data.dom[u][p as I]) as I),
            ])
        };
        let rank = site.phase.pre;
        let empty = Bv::zero(0);
        let losses = &site.job.losses;
        for u in 0..4 {
            for &p in &losses.one[u] {
                one.push(&endpoint(u, p).app(&base), rank, &empty);
            }
        }
        for i in 0..4 {
            let [u, v] = ends(i);
            let mut seen = [false; 2];
            for arc in &site.job.data.rows {
                if arc.i == i {
                    seen[arc.swap] = true;
                }
            }
            for &[p, q] in &losses.two[i] {
                let a = endpoint(u, p);
                let b = endpoint(v, q);
                if seen[0] {
                    two.push(&b.app(&a).app(&base), rank, &empty);
                }
                if seen[1] {
                    two.push(&a.app(&b).app(&base), rank, &empty);
                }
            }
        }
    }
    (one, two)
}

const SPINE: I = 7;
const HEAR: I = SPINE + 2 * PORT + 2 + RAY;

/// One compulsory mark/gate challenge for a row.
pub(super) struct Task<'a> {
    pub phase: &'a Phase,
    pub lane: I,
    pub loss: &'a hearing::Loss,
    pub batch: &'a hearing::Batch,
}

fn tasks(f: &TubeData) -> Vec<Task<'_>> {
    let mut v = vec![];
    for phase in &f.phases {
        for (lane, inbox) in phase.heard.iter().enumerate() {
            for loss in inbox {
                for batch in &loss.batches {
                    v.push(Task { phase, lane, loss, batch });
                }
            }
        }
    }
    v
}

impl Task<'_> {
    fn edge(&self) -> ([Port; 2], bool) {
        let kind = self.loss.kind;
        let row = self.loss.row;
        // A row with votes must occur in a job. Its ports and lane
        // ray indices are stable throughout this phase.
        let lane = &self.phase.snap.lanes[&self.lane];
        if kind == 2 {
            (lane.j[&row].0, lane.gated)
        } else {
            let mut p = book().sp[self.lane].map(|z| Port { i: z.t, g: ID });
            p[kind] = lane.h[kind][&row].0;
            (p, false)
        }
    }

    fn link(&self) -> Bv {
        let (ports, gate) = self.edge();
        Bv::pack(&[
            Bv::new(SPINE, self.lane),
            Bv::new(PORT, encode(ports[0]) as I),
            Bv::new(PORT, encode(ports[1]) as I),
            Bv::new(2, gate as I),
        ])
    }

    fn ray(&self, y: u32) -> I {
        self.phase.snap.lanes[&self.lane].ids[y as I]
    }
}

fn heard(tasks: &[Task]) -> Log {
    let mut log = Log::new(HEAR, RANK_W, JOB);
    for (i, t) in tasks.iter().enumerate() {
        let base = t.link();
        let payload = Bv::new(JOB, i);
        for &y in &t.batch.ban {
            log.push(&Bv::new(RAY, t.ray(y)).app(&base), t.phase.post, &payload);
        }
    }
    log
}

fn select(log: Log, ids: Option<&[usize]>) -> Log {
    if let Some(ids) = ids { log.select(ids) } else { log }
}

mod anchor;
use anchor::Anchor;

fn start(s: &mut Session, rule: &str) {
    s.scan(s.ix());
    let a = s.project(s.root(), rule)[0];
    let pre = s.rank();
    assign::reject(s, a, pre);
}

pub(super) fn register(f: &TubeData, i: &crate::relational_rules::Instance, p: &mut Register) {
    let (one, two) = squares(f);
    p.lazy_reason(
        "Sq.One",
        "T.loss_one",
        one.keys.len(),
        move |ids| select(one, ids),
        |s, _| start(s, "T.start_one"),
    );
    p.lazy_reason(
        "Sq.Two",
        "T.loss_two",
        two.keys.len(),
        move |ids| select(two, ids),
        |s, _| start(s, "T.start_two"),
    );

    let tasks = tasks(f);
    let anchor = Anchor::claim(p, &tasks, i);
    let log = heard(&tasks);
    p.lazy_reason(
        "E.Sym",
        "T.loss_heard",
        log.keys.len(),
        move |ids| select(log, ids),
        move |s, t| anchor.entry(s, t),
    );
}
