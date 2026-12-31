//! Propagate compatibility between the jets of adjacent squares.
//!
//! Like the other solvers here, generates *hints*; not trusted.
//!

use super::*;
use square::{QScene, Squares, square};
use std::path::Path;

mod certificate;
mod paths;
mod pressure;
mod wind;

#[derive(Default)]
pub struct AirData {
    runs: Vec<Run>,
}
dump_impl!(AirData, runs);

impl square::Sidecar for AirData {
    fn step(&mut self, q: &mut Squares, n: &mut Net, clock: &mut Clock, args: &[&str]) -> bool {
        if args[0] != "air" {
            return false;
        }
        let arg = |j: I, v: I| args.get(j).filter(|&&s| s != "").map_or(v, |s| s.parse().unwrap());
        let run = pressure::run(
            self,
            q,
            n,
            clock,
            Config {
                level: arg(1, 0),
                width: arg(2, 4),
                rounds: arg(3, 2),
                sharp: arg(4, 0) != 0,
                ac_only: arg(5, 0) != 0,
            },
        );
        assert!(args.len() <= 6);
        self.runs.push(run);
        true
    }

    fn save(&self, _: &Net, dir: &Path) {
        self.write_dump(dir.join("air"));
    }
}

impl BandComponent for AirData {
    fn register<'a>(
        &'a self,
        k: &'a BandData,
        _i: &'a crate::relational_rules::Instance,
        r: &mut Register<'a>,
    ) {
        if r.schema().preds.contains_key("Air.Jet") {
            certificate::register(r, k);
        }
    }

    fn load(dir: &Path) -> Self {
        let path = dir.join("air");
        if path.exists() { Self::read_dump(path) } else { Self::default() }
    }
}

struct Config {
    /// 0=pressure where near bow (or that on back-jet) hits narrow
    /// marks at both ends; 1=either end; 2=all
    level: I,
    /// Max number of pipe possibilities of a narrow mark
    width: I,
    rounds: I,
    /// Sharper allowance of flights without far crown (use snapshot)
    sharp: bool,
    /// Skip pair deletions by length-two consistency
    ac_only: bool,
}

// Geometric computations

fn eligible(s: &Square, u: I) -> bool {
    s.c[u].is_some_and(|c| c.t < T && c.p.iter().all(|&p| pipe(c.t, p).on()))
}

fn here(s: &Square, u: I, g: G, backstep: bool) -> Bow {
    let x = s.corner(u);
    let [p, q] = x.p.map(|a| g.p(x.t, a));
    if backstep { bow(p, 0, p) } else { bow(p, g.gap(s.gap(u)), q) }
}

fn targets(s: &Square) -> impl Iterator<Item = I> + '_ {
    (0..4).filter(move |&u| eligible(s, u) && spot(s, u).is_some())
}

// Trace descriptions. Run.stamp is a Squares snapshot.
// Reserve some ranks at transitions (e.g., for caching by later passes).

fn wave(clock: &mut Clock) -> Stamp {
    clock.reserve(5) + 4
}

/// Serialization abbreviations
fn port(p: Port) -> u64 {
    assert!(p.i < 1 << 24 && p.g.0 < 1 << 11);
    p.i as u64 | ((p.g.0 as u64) << 24)
}

fn to_port(x: u64) -> Port {
    Port { i: (x as I) & 0xffffff, g: G((x >> 24) as I) }
}

fn bin(b: Bow) -> u32 {
    let [a, c] = b.p;
    assert!(a < 1024 && c < 1024 && b.d < 16);
    small(a + (c << 10) + (b.d << 20))
}

fn to_bow(b: u32) -> Bow {
    let z = b as I;
    Bow { p: [z & 1023, (z >> 10) & 1023], d: z >> 20 }
}

type Marks = [u32; 2];

struct Run {
    epoch: I,
    stamp: Stamp,
    // pressure data using initial node dyads
    static_rank: Stamp,
    // (node, marks, possible bows)
    moves: Vec<(u32, Marks, Vec<u32>)>,
    // (node, two bows, distance mask)
    breeze: Vec<(u32, u32, u32, u8)>,
    passes: Vec<Pass>,
    charts: Vec<paths::Losses>,
}
dump_impl!(Run, epoch, stamp, static_rank, moves, breeze, passes, charts);

struct Pass {
    input_rank: Stamp,
    // (node, bow, flight must have far crown with port in list)
    flight: Vec<(u32, u32, Vec<u64>)>,
    // (node, port, opposing sight-distance categories ruled out)
    sight: Vec<(u32, u64, u8)>,

    rank: Stamp,
    // (node, bow, marks used, ports of excluded jets)
    bans: Vec<(u32, u32, Marks, Vec<u64>)>,
}
dump_impl!(Pass, input_rank, flight, sight, rank, bans);
