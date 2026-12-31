//! Constraints between configurations along a band of adjacent squares.

use super::*;

/// Shared base pair table and square list, in certified atlas order.
fn source() -> &'static Source {
    static SRC: OnceLock<Source> = OnceLock::new();
    SRC.get_or_init(|| Source::project(representatives()).paths())
}

#[macro_use]
mod driver;
use driver::*;

type AngularData = angle_support::AngularData;
mod angle_support;

/// Static angular catalog.
fn catalog() -> &'static angle_support::Catalog {
    static CAT: OnceLock<angle_support::Catalog> = OnceLock::new();
    CAT.get_or_init(|| angle_support::Catalog::new(source()))
}

mod node;

use node::{NodeData, Nodes, VVert};

mod edge;
use edge::*;

mod payoff;
use payoff::PayoffData;

mod square;
use square::SquareData;

mod tube;
use tube::TubeData;

mod air;
use air::AirData;

pub(crate) fn run() {
    let args = crate::arguments().skip(1).collect::<Vec<_>>();
    open();
    match args.first().map(|s| s.as_str()) {
        Some("solve") => solve_main(&args[1..]),
        _ => driver_main(&args),
    }
}
