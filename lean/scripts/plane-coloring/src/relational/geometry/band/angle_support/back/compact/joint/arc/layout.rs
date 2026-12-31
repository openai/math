//! Temporal cohorts and label compression.
//!
//! For smaller packet-cover obligations, split tasks into periods. In
//! each period we only need edges alive at its beginning. Pages within
//! a period work with local dictionaries (= labels) for rays and for
//! signatures. This also lets us keep red layers sparse, forgetting
//! signatures not occurring on edges.

use super::*;

pub(super) struct Calendar {
    pub period: Table, // task → period
    pub start: Table,  // region = period ++ spine → first time
}

const PERIODS: usize = 1 << PERIOD;
const TOP: usize = (1 << RANK_W) - 1;

fn region(period: usize, sp: usize) -> usize {
    (period << SP) + sp
}

/// Greedy splits for one spine. Aim to omit task × edge pairs.
/// Put overhead on additional edge copies.
fn schedule(tasks: &mut [usize], expires: &mut [usize]) -> Vec<usize> {
    const OVERHEAD: usize = 800;

    if tasks.is_empty() {
        return vec![];
    }
    tasks.sort_unstable();
    expires.sort_unstable();
    let edges = |i: usize| expires.len() - expires.partition_point(|&d| d <= tasks[i]);

    let mut cuts = vec![0];
    while cuts.len() < PERIODS {
        let (mut gain, mut split) = (0, 0);
        let mut end = tasks.len();
        for &first in cuts.iter().rev() {
            let all = edges(first);
            for i in first + 1..end {
                if tasks[i - 1] == tasks[i] {
                    continue;
                }
                let e = edges(i);
                let save = (all - e) * (end - i);
                let pay = e * OVERHEAD;
                if save > gain + pay {
                    gain = save - pay;
                    split = i;
                }
            }
            end = first;
        }
        if gain == 0 {
            break;
        }
        cuts.push(split);
        cuts.sort_unstable();
    }
    cuts.into_iter().map(|i| tasks[i]).collect()
}

impl Calendar {
    pub(super) fn new(keys: Table, dates: Table, tasks: &Tasks) -> Self {
        let mut starts = vec![TOP; 1 << REGION];
        let mut times = vec![vec![]; 1 << SP];
        let mut expirations = vec![vec![]; 1 << SP];
        for (t, _) in &tasks.0 {
            times[t.sym.resize(SP).to_usize()].push(t.rank as usize - 1);
        }
        for e in input(keys, dates) {
            expirations[e.sp].push(e.date);
        }
        for sp in 0..1 << SP {
            let cuts = schedule(&mut times[sp], &mut expirations[sp]);
            for (p, i) in cuts.into_iter().enumerate() {
                starts[region(p, sp)] = i;
            }
        }

        Self {
            period: table(
                PERIOD,
                tasks.0.iter().map(|(t, _)| {
                    let sp = t.sym.resize(SP).to_usize();
                    (0..PERIODS).rfind(|&p| starts[region(p, sp)] < t.rank as usize).unwrap()
                }),
            ),
            start: table(RANK_W, starts),
        }
    }

    pub(super) fn region(&self, i: usize, sp: usize) -> usize {
        region(self.period.data().word(i, 0) as usize, sp)
    }

    /// Edge copies in all periods (by page, in input order).
    pub(super) fn pages(&self, keys: Table, dates: Table) -> Vec<Vec<InputEdge>> {
        let mut out = vec![vec![]; NPAGES];
        let starts = self.start.data();
        for e in input(keys, dates) {
            for p in 0..PERIODS {
                let r = region(p, e.sp);
                if starts.word(r, 0) as usize >= e.date {
                    break;
                }
                out[page(r, e.slot)].push(e);
            }
        }
        out
    }
}

#[derive(Clone, Copy)]
pub(super) struct InputEdge {
    sp: usize,
    pub y: usize,
    pub z: usize,
    slot: usize,
    pub date: usize,
}

fn input(keys: Table, dates: Table) -> impl Iterator<Item = InputEdge> {
    let m = (1 << RAY) - 1;
    let keys = keys.data();
    let dates = dates.data();
    (0..keys.len()).map(move |i| {
        let key = keys.word(i, 0) as usize;
        let y = (key >> RAY) & m;
        InputEdge {
            sp: key >> (RAY * 2),
            y,
            z: key & m,
            slot: adjacency().rays[y].d,
            date: dates.word(i, 0) as usize,
        }
    })
}

impl InputEdge {
    /// Returns (zone, signature).
    pub(super) fn sig(self, side: bool) -> (usize, u16) {
        let zone = cell(self.slot, side);
        let t = crate::geometry::band::book().sp[self.sp].map(|p| p.t);
        let sig = |y: usize| {
            crate::geometry::band::angle_support::joint::sig(t, adjacency().rays[y], side)
        };
        (zone, (sig(self.y) + (sig(self.z) << 8)) as u16)
    }
}

pub(super) struct CodeLayout {
    pub encode: Table,    // (ray, period) → label; zero if absent
    pub decode: Segments, // by region and slot
    pub sig_base: Table,  // zone → starting signature
    pub sigs: Table,      // by zone, sorted
    pub sig_w: usize,
}

pub(super) struct Layout {
    pub pages: Vec<Page>,
}

#[derive(Default)]
pub(super) struct Page {
    /// If indexed as a signature area (zone), local signature dictionary.
    pub sigs: Vec<u16>,
    /// If indexed as a ray area (slot), local ray dictionary.
    rays: Vec<usize>,
}

impl Page {
    pub(super) fn words(&self) -> usize {
        ceil(self.rays.len() + 1)
    }

    pub(super) fn ray(&self, y: usize) -> usize {
        self.rays.binary_search(&y).map_or(0, |i| i + 1)
    }
}

impl Layout {
    pub(super) fn new(inputs: &[Vec<InputEdge>]) -> Self {
        let mut pages: Vec<_> = (0..NPAGES).map(|_| Page::default()).collect();
        for (p, list) in inputs.iter().enumerate() {
            let r = p >> GAP;
            for e in list {
                for side in [false, true] {
                    let (z, sig) = e.sig(side);
                    pages[page(r, z)].sigs.push(sig);
                }
                pages[p].rays.push(e.y);
                pages[page(r, shift(e.slot))].rays.push(e.z);
            }
        }
        for p in &mut pages {
            p.sigs.sort_unstable();
            p.sigs.dedup();
            p.rays.sort_unstable();
            p.rays.dedup();
        }

        Self { pages }
    }

    pub(super) fn code(&self) -> CodeLayout {
        let mut encode = vec![0; adjacency().rays.len() * PERIODS];
        let mut decode = vec![];
        let mut sig_base = vec![];
        let mut sigs = vec![];
        for (i, p) in self.pages.iter().enumerate() {
            let period = i >> (GAP + SP);
            let mut rays = vec![0];
            for &y in &p.rays {
                encode[y * PERIODS + period] = rays.len();
                rays.push(y);
            }
            decode.push(rays);
            sig_base.push(sigs.len());
            sigs.extend(p.sigs.iter().map(|&v| (i << 16) + v as usize));
        }

        CodeLayout {
            encode: table(BITS + bits(self.pages.iter().map(Page::words).max().unwrap()), encode),
            decode: Segments::new(RAY, decode),
            sig_base: table(bits(sigs.len()), sig_base),
            sigs: table(PAGE + 16, sigs),
            sig_w: BITS + bits(self.pages.iter().map(|p| ceil(p.sigs.len())).max().unwrap()),
        }
    }
}
