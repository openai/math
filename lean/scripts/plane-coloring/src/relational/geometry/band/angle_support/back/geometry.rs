//! Pinned-layer and key geometry needed for proof generation.
//!
//! Phases in (0,1], with phase 1 the integer. The stock slot is the slot
//! of the **next** integer (or itself in the integer case). Cells and full
//! gaps in the Lean predicates need not follow this slot convention.

use super::*;

/// Index 6 * layer + slot, or zero at node.
pub(super) type Z = usize;

pub(super) fn zone(z: Z) -> Zone {
    Zone { layer: z / 6, slot: z % 6 }
}

pub(super) struct Geo {
    n: usize,
    pins: Option<Gap>,
}

impl Geo {
    pub fn new(n: usize, pins: Option<Gap>) -> Self {
        Self { n, pins }
    }

    pub fn node(&self) -> bool {
        self.n == 0
    }

    pub fn nz(&self) -> usize {
        (6 * self.n).max(1)
    }

    pub fn pin(&self, z: Z) -> Gap {
        if self.node() {
            return 0;
        }
        Zone { layer: self.n - 1, slot: 0 }.gap(zone(z))
    }

    fn db(&self, z: Z) -> Gap {
        let Some(d) = self.pins else {
            return 0;
        };
        Zone { layer: 1, slot: d.div_ceil(2) % 6 }.gap(zone(z))
    }

    pub fn encode(&self, z: Z) -> Bv {
        Bv::new(8, self.pin(z) + 16 * self.db(z))
    }

    pub fn cells(&self, z: Z, side: bool) -> usize {
        if self.node() {
            return 0;
        }
        let a = cell(self.pin(z), side);
        match self.pins {
            Some(_) => a + 8 * cell(self.db(z), side),
            None => a,
        }
    }

    /// Increase angle by j in ambient orientation.
    pub fn shift(&self, z: Z, j: usize) -> Z {
        if self.node() { 0 } else { z - z % 6 + (z + j) % 6 }
    }

    pub fn open(&self, z: Z) -> bool {
        z / 6 % 2 == 0
    }

    pub fn ok(&self, a: Z, d: Gap, b: Z) -> bool {
        if self.node() {
            return d < 12;
        }
        order(a, d, b).is_some()
    }
}

/// Order of phases a,b for gap d from a to b, if possible.
pub(super) fn order(a: Z, d: Gap, b: Z) -> Option<usize> {
    zone(a).orders(zone(b)).find(|&k| d == gap(a % 6, b % 6, k))
}

pub(super) fn cell(d: Gap, side: bool) -> usize {
    if side || d % 2 == 1 { d / 2 } else { (d / 2 + 5) % 6 }
}
