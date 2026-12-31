//! Volleys solver helper: sparse blockers for a failed Joint reachability anchor.
//!
//! Given a row where some labels have already been abolished (`!live`),
//! and an anchor where Joint reachability failed (no seam-to-seam lap), we want
//! few of the prior abolitions to warrant that failure. We greedily
//! add back labels, testing for laps via incremental reachability.

use super::*;

pub struct Blocker {
    // Slots for gap seams
    slot: Vec<u8>,
    // incident arcs indexed both ways
    inc: Vec<Vec<Incident>>,
    n: I, // states
}

const SOURCE: u16 = 0;
const SINK: u16 = 1;

// Stored for both neighboring labels.
struct Incident {
    other: u16,
    slot: u8,
    end: bool,
    src: u16,
    dst: u16,
}

impl Blocker {
    pub fn new(t: [I; 2], y: &[Ray], rel: &Relation) -> Self {
        let g = Graph::new(t, y, rel);
        let slot = g.slot.iter().map(|&s| s as u8).collect();
        let mut inc: Vec<Vec<_>> = (0..y.len()).map(|_| vec![]).collect();
        let n = g.ids.len() * 2 + 2;
        assert!(n <= u16::MAX as I && y.len() <= u16::MAX as I);
        for Group { way: w, ys, slot } in g.groups {
            let entry = |other: I| Incident {
                other: other as u16,
                slot: slot as u8,
                end: w.end,
                src: (w.src(0) + 2) as u16,
                dst: (w.dst(0) + 2) as u16,
            };
            for [x, z] in ys {
                inc[x].push(entry(z));
                inc[z].push(entry(x));
            }
        }
        Self { slot, inc, n }
    }

    pub fn demand(
        &self,
        ix: &[I],
        columns: &Relation,
        live: &[bool],
        ys: &[I],
        demanded: &mut [bool],
    ) {
        if ys.is_empty() || live.iter().zip(&*demanded).all(|(l, d)| *l || *d) {
            return;
        }
        let mut on = vec![0; self.slot.len()];
        let mut net = Net::new(self.n);
        let mut testing = vec![];
        for &y in ys {
            let slot = self.slot[ix[y]];
            on.fill(0);
            net.reset();
            testing.clear();
            for (j, &x) in ix.iter().enumerate() {
                if demanded[j] {
                    continue;
                }
                let bits = columns.get(j, y, 0) as u8
                    | (columns.get(j, y, 1) as u8) << 1
                    | (columns.get(j, y, 2) as u8) << 2;
                if bits == 0 {
                    continue;
                }
                if live[j] {
                    on[x] = bits;
                    net.enable(slot, &self.inc[x], bits, &on);
                } else {
                    testing.push((j, bits));
                }
            }
            if testing.is_empty() {
                continue;
            }
            assert!(net.spread(), "Convoy anchor had a lap");
            for &(j, bits) in &testing {
                let x = ix[j];
                let start = net.edges.len();
                on[x] = bits;
                net.enable(slot, &self.inc[x], bits, &on);
                if !net.spread() {
                    net.undo(start);
                    on[x] = 0;
                    demanded[j] = true;
                }
            }
        }
    }
}

/// Spread additions, or undo a step if the sink was reached.
struct Net {
    head: Vec<u32>, // 1-indexed linked
    edges: Vec<(u16, u16, u32)>,
    reach: Vec<bool>,
    stack: Vec<u16>, // newly reached vertices
}
impl Net {
    fn new(n: I) -> Self {
        Self { head: vec![0; n], edges: vec![], reach: vec![false; n], stack: vec![] }
    }
    fn reset(&mut self) {
        self.stack.clear();
        self.head.fill(0);
        self.edges.clear();
        self.reach.fill(false);
        self.reach[SOURCE as I] = true;
    }

    fn mark(&mut self, b: u16) {
        self.reach[b as I] = true;
        self.stack.push(b);
    }

    fn edge(&mut self, a: u16, b: u16) {
        if a == b || self.reach[b as I] {
            return;
        }
        if self.reach[a as I] {
            self.mark(b);
        } else {
            self.edges.push((a, b, self.head[a as I]));
            self.head[a as I] = u32::try_from(self.edges.len()).unwrap();
        }
    }

    fn enable(&mut self, slot: u8, inc: &[Incident], bits: u8, on: &[u8]) {
        for e in inc {
            let mut k = bits & on[e.other as I];
            while k != 0 {
                let i = k.trailing_zeros() as u16;
                k &= k - 1;
                let a = e.src + i / 2;
                let b = e.dst + u16::from(i != 0 && !e.end);
                if i == 1 && slot == e.slot {
                    self.edge(SOURCE, b);
                    self.edge(a, SINK);
                } else {
                    self.edge(a, b);
                }
            }
        }
    }

    fn spread(&mut self) -> bool {
        let mut i = 0;
        while !self.reach[SINK as I] {
            if i == self.stack.len() {
                self.stack.clear();
                return true;
            }
            let mut j = self.head[self.stack[i] as I];
            while j != 0 {
                let (_, b, next) = self.edges[j as I - 1];
                if !self.reach[b as I] {
                    self.mark(b);
                }
                j = next;
            }
            i += 1;
        }
        false
    }
    fn undo(&mut self, start: I) {
        for a in self.stack.drain(..) {
            self.reach[a as I] = false;
        }
        while self.edges.len() > start {
            let (a, _, next) = self.edges.pop().unwrap();
            self.head[a as I] = next;
        }
    }
}
