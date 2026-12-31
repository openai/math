//! Ledger reasons for square propagation.

use super::*;
use crate::band_claims::Log;

fn any_via_one(s: &mut Session, a: Atom) {
    let any = s.project(a, "Sq.one_any")[0];
    s.invoke(any);
}

// Death reasons: either a missing ray or an empty domain test.

fn lists(history: &History) -> impl Iterator<Item = &Deaths> {
    history.opens.iter().map(|o| &o.deaths).chain(history.votes.iter().map(|v| &v.deaths))
}

pub(super) fn deaths<'a>(pack: &mut Pack<'a>, history: &'a History, leases: Option<&EdgeData>) {
    let mut ray = Log::new(SQ, RANK_W, BAR);
    let mut empty = Log::new(SQ, RANK_W, EPOCH + IX + BAR + 1);
    for d in lists(history) {
        for &(sq, t) in &d.ray {
            ray.push(&Bv::new(SQ, sq as I), d.stamp, &Bv::new(BAR, t as I));
        }
        for &(sq, i) in &d.empty {
            // Start the empty-domain check at the incident endpoint
            // with shortest frontier list.
            let (e, r) = incidences(sq as I)
                .iter()
                .flat_map(|e| [(e, 0), (e, 1)])
                .filter(|(e, r)| e.u[*r] == i as I)
                .min_by_key(|(e, r)| leases.and_then(|l| l.port_count(d.epoch, e.id, *r)))
                .unwrap();
            empty.push(
                &Bv::new(SQ, sq as I),
                d.stamp,
                &Bv::pack(&[
                    Bv::new(EPOCH, d.epoch),
                    Bv::new(IX, i as I),
                    Bv::new(BAR, e.bar[0]),
                    Bv::new(1, r),
                ]),
            );
        }
    }

    pack.lazy_reason(
        ANY,
        "Sq.Any.ray",
        ray.keys.len(),
        move |ids| selected(ray, ids),
        |s, play| {
            s.scan(s.ix());
            let sym = s.call(s.root(), "Sq.any_bar", play).atoms[0];
            edge_negative(s, sym);
        },
    );

    pack.lazy_reason(
        ANY,
        "Sq.Any.empty",
        empty.keys.len(),
        move |ids| selected(empty, ids),
        move |s, play| {
            s.scan(s.ix());
            let a = s.call(s.root(), "Sq.any_one", play.extract(0, EPOCH + IX)).atoms[0];
            bars::cover(s, a, play.extract(EPOCH + IX, BAR + 1));
        },
    );
}

fn selected(log: Log, ids: Option<&[usize]>) -> Log {
    if let Some(ids) = ids { log.select(ids) } else { log }
}

// Reasons for edge losses: every occurrence impossible.

const SPINE: usize = 7;
const RAY: usize = 18;
const PACKED_LINK: usize = SPINE + 2 * PORT + 2; // edge ledger key convention
const PACKED_KEY: usize = PACKED_LINK + RAY;

#[derive(Clone, Copy)]
enum Mode {
    Root,
    Half,
    Joint,
}

struct Batch<'a> {
    spine: I,
    ports: [u64; 2],
    gate: bool,
    rays: &'a [u32],
    rank: Stamp,
    play: usize,
}

impl Mode {
    fn batches(self, history: &History, mut f: impl FnMut(Batch)) {
        for v in &history.votes {
            let epoch = v.deaths.epoch;
            for (spine, loss) in v.lanes.iter().enumerate() {
                let roots = book().sp[spine].map(|z| encode(Port { i: z.t, g: ID }));
                let rank = v.end;
                match self {
                    Mode::Root => {
                        f(Batch {
                            spine,
                            ports: roots,
                            gate: false,
                            rays: &loss.root,
                            rank,
                            play: 0,
                        });
                    }
                    Mode::Half => {
                        for r in 0..2 {
                            for &(p, ref rays) in &loss.half[r] {
                                let mut ports = roots;
                                ports[r] = p;
                                f(Batch {
                                    spine,
                                    ports,
                                    gate: false,
                                    rays,
                                    rank,
                                    play: epoch | (r << EPOCH),
                                });
                            }
                        }
                    }
                    Mode::Joint => {
                        for &(ports, ref rays) in &loss.joint {
                            f(Batch { spine, ports, gate: loss.gate, rays, rank, play: epoch });
                        }
                    }
                }
            }
        }
    }

    fn log(self, history: &History, total: usize, mut ids: Option<&[usize]>) -> Log {
        let n = ids.map_or(total, |l| l.len());
        let width = match self {
            Mode::Root => 0,
            Mode::Half => EPOCH + 1,
            Mode::Joint => EPOCH,
        };
        let mut log = Log {
            keys: Column::with_capacity(PACKED_KEY, n),
            ranks: Column::with_capacity(RANK_W, n),
            payload: Column::with_capacity(width, n),
        };

        let mut offset = 0;
        self.batches(history, |b| {
            let lo = offset;
            offset += b.rays.len();
            if ids.is_some_and(|l| l.first().is_none_or(|&i| i >= offset)) {
                return;
            }

            let play = Bv::new(width, b.play);
            let link = Bv::pack(&[
                Bv::new(SPINE, b.spine),
                Bv::new(PORT, b.ports[0] as I),
                Bv::new(PORT, b.ports[1] as I),
                Bv::new(2, b.gate as I),
            ]);

            let mut push = |y: u32| {
                let key = Bv::new(RAY, y as I).app(&link);
                log.push(&key, b.rank, &play);
            };
            if let Some(list) = &mut ids {
                while let Some((&i, rest)) = list.split_first() {
                    if i >= offset {
                        break;
                    }
                    push(b.rays[i - lo]);
                    *list = rest;
                }
            } else {
                for &y in b.rays {
                    push(y);
                }
            }
        });
        log
    }

    fn proof(self, s: &mut Session, play: Tm, nav: turn::Navigation) {
        s.scan(s.ix());
        match self {
            Mode::Root => {
                let call = s.call(s.root(), "Sq.edge_any", play);
                s.scan(call.witness);
                s.invoke(call.atoms[0]);
            }
            Mode::Half => nav.proof(s, play),
            Mode::Joint => {
                let call = s.call(s.root(), "Sq.edge_two", play);
                s.scan(call.witness);
                let a = call.atoms[0];
                let endpoints = s.project(a, "Sq.two_one");
                any_via_one(s, endpoints[0]);
                for b in endpoints {
                    refute_one(s, b);
                }
                s.invoke(a);
                let reversed = s.project(a, "Sq.two_swap")[0];
                s.invoke(reversed);
            }
        }
    }
}

pub(super) fn votes<'a>(pack: &mut Pack<'a>, history: &'a History) {
    let nav = turn::Navigation::new(history);
    for (name, mode) in
        [("Sq.vote_root", Mode::Root), ("Sq.vote_half", Mode::Half), ("Sq.vote_joint", Mode::Joint)]
    {
        let mut total = 0;
        mode.batches(history, |b| total += b.rays.len());
        pack.lazy_reason(
            EDGE,
            name,
            total,
            move |ids| mode.log(history, total, ids),
            move |s, play| mode.proof(s, play, nav),
        );
    }
}
