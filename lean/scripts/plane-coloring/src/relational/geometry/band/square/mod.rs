//! Square propagation for the fixed Band instances.
//!
//! A scene associates square projections to edge and node variables. Enforce consistency among
//! these projections and retain a reason for each exclusion.
//!

use super::*;
use std::path::Path;

mod certificate;
pub mod solve;
pub use certificate::{use_next, use_one};

/// Scene constraint at one atlas square.
///
/// `dom[u]` empty for a passive or unreachable corner (one on no bar);
/// otherwise the allowed canonical frontier ports are
/// `dom[u][i]` for `ok[u][i]`. Corner numbers are as in the atlas.
/// No change to the domains or flags except setting flags to false to
/// further restrict the ports.
#[derive(Default)]
pub struct QScene {
    pub dom: [Vec<Port>; 4],
    pub ok: [Vec<bool>; 4],
    pub arc: Vec<QArc>,
}

/// One oriented incidence on an active bar, including both directions.
pub struct QArc {
    pub id: I,       // lane id
    pub x: I,        // ray (local id)
    pub bar: [I; 2], // atlas bar ids (rooted at each end)
    pub u: [I; 2],   // corner at each end
    // map corner → endpoint
    pub h: [Vec<I>; 2], // h[r][i] is H row for dom[u[r]][i]

    /// Whether the joint-edge constraint is mandatory on all domain pairs.
    pub need: bool,
    /// Pairs of domain indices with corresponding row of J.
    /// Every J possibility with both endpoints ok is included.
    pub j: Vec<([I; 2], I)>,
}

/// Snapshot for a selected subset of squares after checking H domains.
pub struct Board {
    pub stamp: Stamp,
    pub rows: Vec<(I, Option<QScene>)>,
}

/// Square-based restrictions. Typically call `Squares::open`,
/// restrict some rows, then call `Squares::vote`.
pub trait Sidecar {
    fn step(&mut self, _q: &mut Squares, _n: &mut Net, _clock: &mut Clock, _args: &[&str]) -> bool {
        false
    }
    fn save(&self, _n: &Net, _dir: &Path) {}
}

impl Sidecar for () {}

#[derive(Default)]
pub struct Squares {
    hist: solve::History,
}
dump_impl!(Squares, hist);

impl Squares {
    pub fn open(&mut self, n: &Net, clock: &mut Clock, want: impl Fn(I) -> bool) -> Board {
        self.hist.open(n, clock, want)
    }

    /// Use all the snapshot restrictions.
    /// Checks domains also on all non-snapshot squares, then transmits losses to
    /// the lanes. The net must be unchanged since the snapshot.
    ///
    /// May remove squares and clear bits on H and J rows; no other changes.
    pub fn vote(&mut self, n: &mut Net, clock: &mut Clock, board: Board) {
        self.hist.vote(n, clock, Some(board), true);
    }
}

#[derive(Default)]
pub struct SquareData {
    squares: Squares,
    // solver only
    tube: TubeData,
    air: AirData,
}
dump_impl!(SquareData, squares, tube, air);

impl Extension for SquareData {
    fn step(&mut self, n: &mut Net, clock: &mut Clock, args: &[&str]) -> bool {
        // A domain vote restricts H. A pair vote also restricts J.
        if matches!(args, ["square-domains"] | ["square-pairs"]) {
            self.squares.hist.vote(n, clock, None, args[0] == "square-pairs");
            return true;
        }
        Sidecar::step(&mut self.tube, &mut self.squares, n, clock, args)
            || Sidecar::step(&mut self.air, &mut self.squares, n, clock, args)
    }

    fn save(&self, n: &Net, dir: &Path) {
        self.squares.write_dump(dir.join("sq"));
        Sidecar::save(&self.tube, n, dir);
        Sidecar::save(&self.air, n, dir);
    }
}

impl BandComponent for SquareData {
    fn dictionary(&self, _k: &BandData, args: &mut crate::relational_rules::Args) {
        certificate::dictionary(&self.squares.hist, args)
    }

    fn register<'a>(
        &'a self,
        k: &'a BandData,
        _i: &'a crate::relational_rules::Instance,
        r: &mut Register<'a>,
    ) {
        if r.schema().preds.contains_key("Sq.Any") {
            let edge = r.has_ledger("E.Sym");
            certificate::register(r, &self.squares.hist, edge, Some(&k.edge));
        }
    }

    fn load(dir: &Path) -> Self {
        let path = dir.join("sq");
        if path.exists() {
            Self { squares: Squares::read_dump(path), ..Self::default() }
        } else {
            Self::default()
        }
    }
}

pub fn square(id: I) -> &'static Square {
    &book().sq[source().sel[id]]
}

impl SquareData {
    /// Whitelist of remaining squares at Board opening.
    pub fn alive(&self, stamp: Stamp) -> &[u32] {
        &self.squares.hist.opens.iter().find(|o| o.end == stamp).unwrap().live
    }
}

impl SquareData {
    pub fn domains(&self, stamp: Stamp, mut f: impl FnMut(u32, &[Vec<u64>; 4])) {
        for s in &self.squares.hist.opens.iter().find(|o| o.end == stamp).unwrap().selected {
            f(s.sq, &s.dom);
        }
    }
}
