//! Pre-backend rough cost model for profiling.
//!
//! This is for **order of magnitude and relative comparisons**. Looks
//! only at shapes; ignores actual data, checkpointing, pruning, domain
//! restrictions, resource limits, and any effects of job partitioning.
//! In particular gathers are charged as fairly expensive (close to
//! random patterns); they may be much cheaper for structured/local
//! patterns or low actual table index width. For scalar ops assumes
//! moderate cache reuse for masks and little reuse between chunks.
//! Disk estimate includes oleans + binary proof inputs (both compressed
//! only in the sense of packing bits); spill cost a crude proxy from
//! compute work.
//!
//! Assumes widths, lengths in backend bounds.
use super::*;
use crate::relational_algebra::bits;

#[derive(Clone, Copy, Default, Debug)]
pub struct Cost {
    pub cpu_us: u64,
    pub disk_bytes: u64,
}

impl std::ops::Add for Cost {
    type Output = Self;
    fn add(self, y: Self) -> Self {
        Self {
            cpu_us: self.cpu_us.saturating_add(y.cpu_us),
            disk_bytes: self.disk_bytes.saturating_add(y.disk_bytes),
        }
    }
}
impl std::ops::AddAssign for Cost {
    fn add_assign(&mut self, y: Self) {
        *self = *self + y;
    }
}
impl std::iter::Sum for Cost {
    fn sum<I: Iterator<Item = Self>>(it: I) -> Self {
        it.fold(Self::default(), |x, y| x + y)
    }
}
impl Cost {
    pub(crate) fn new(cpu_us: usize, disk_bytes: usize) -> Self {
        Self { cpu_us: cpu_us as _, disk_bytes: disk_bytes as _ }
    }
    fn large(cpu: u128, disk: u128) -> Self {
        Self {
            cpu_us: cpu.try_into().unwrap_or(u64::MAX),
            disk_bytes: disk.try_into().unwrap_or(u64::MAX),
        }
    }
}
impl std::fmt::Display for Cost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:.2}s {:.2}MB", self.cpu_us as f64 / 1e6, self.disk_bytes as f64 / 1e6)
    }
}

pub const TARGET_ROWS: usize = 131072;

/// Settings for the computational (SIMD) layer of a certificate.
#[non_exhaustive]
#[derive(Clone, Copy, Debug)]
pub struct BackendConfig {
    /// Approximate target size per job (Lean module),
    /// based on CPU µs, disk bytes, memory volume.
    /// **Not** a hard cap.
    pub job_target: usize,
    /// SIMD target block size. Use a power of two.
    pub rows: usize,
    /// See SIMD `Backend.Config` for these fields.
    pub budget: usize,
    pub packet_bits: usize,
    pub factor: usize,
    pub compress: usize,
    pub verbose: bool,
}
impl Default for BackendConfig {
    fn default() -> Self {
        Self {
            job_target: 130_000_000,
            rows: TARGET_ROWS,
            // Split large reductions to limit peak memory during verification.
            budget: 10_000_000_000,
            packet_bits: 12 << 20,
            factor: 200,
            compress: 0,
            verbose: true,
        }
    }
}
impl BackendConfig {
    pub(crate) fn start(&self) -> usize {
        self.rows.clamp(1, 1 << 20)
    }
}

fn depth(n: usize) -> usize {
    bits(n.saturating_sub(1))
}

fn point(op: &Op, w: usize) -> (usize, usize, usize) {
    let b = w.max(1);
    let d = depth(w);
    use Op::*;
    let (k, t) = match *op {
        Data(..) | Index(..) | Cat(..) | Drop(..) | Lookup(..) | Rank(..) => (0, 0),
        Lit(_, ref v) => {
            let a = v
                .words()
                .iter()
                .enumerate()
                .rev()
                .find(|(_, x)| **x != 0)
                .map_or(0, |(j, &x)| j * 64 + bits(x as usize));
            if a == 0 {
                return (1, w, 20);
            }
            return (a * (2 * d + 2), w, 12 * d + 40 * a);
        }
        App(..) => (3 * b, 15),
        Extract(s, _, x) => {
            let rem = x.w().saturating_sub(s);
            (2 * w.min(rem) + if s == 0 { 0 } else { rem }, 20)
        }
        Mux(..) => (9 * b, 20 + 12 * d),
        Not(..) => (2 * b, 7),
        And(..) | Or(..) | Xor(..) => (w, 4),
        Eq(x, _) => (8 * x.w().max(1), 25 + 10 * depth(x.w())),
        Ult(x, _) => {
            let h = depth(x.w());
            ((12 + 2 * h) * x.w().max(1), 40 + 16 * h)
        }
        Add(..) | Sub(..) => ((10 + 5 * d) * b, 35 + 16 * d),
        Mul(..) => ((20 * (w + 1) + 10 + 5 * d) * b, (w + 2) * (100 + 16 * d)),
        Udiv(..) | Umod(..) => ((45 + 7 * d) * b * (w + 1), (w + 1) * (220 + 44 * d)),
        Shl(_, y) | Lshr(_, y) => {
            let p = d.min(y.w());
            (b * (12 + 13 * p) + 12 * y.w(), (p + 1) * (65 + 13 * d) + 10 * depth(y.w()))
        }
    };
    (k, 0, t)
}

impl Col {
    pub(crate) fn piggy(self) -> Option<Col> {
        let Op::Lookup(t, x) = self.op() else { return None };
        let Op::Rank(k, u, _) = x.op() else { return None };
        (u == t && k >= bits(t.n())).then_some(x)
    }

    /// Estimated local grid.
    pub fn grid(self, cfg: &BackendConfig) -> usize {
        if let Some(x) = self.piggy() {
            return x.grid(cfg);
        }
        let n = self.n();
        let w = self.w();
        let op = self.op();
        let mut width = op.args().into_iter().fold(w, |m, x| m.max(x.w()));
        if let Op::Extract(s, ..) = op {
            width = width.max(s);
        }
        let pw = match op {
            Op::Lookup(t, _) => (w + bits(t.n())).max(1),
            Op::Rank(_, t, _) => 2 * t.w() + bits(t.n() + 1),
            _ => 0,
        };
        let (k, b, _) = point(&op, w);
        let mut r = cfg.start();
        while r > 1 {
            let l = n.min(r);
            let bits = k.saturating_mul(l).saturating_add(b);
            if pw * r <= cfg.packet_bits.min(1 << 25)
                && width * r <= 1 << 26
                && bits <= 1_000_000_000.max(cfg.budget / 2)
            {
                break;
            }
            r /= 2;
        }
        r
    }

    pub(crate) fn regrid(self, x: usize, y: usize) -> Cost {
        let n = self.n();
        let w = self.w();
        let lo = x.min(y);
        let hi = x.max(y).min(n);
        if lo >= hi {
            return Cost::default();
        }
        let layers = depth(hi.div_ceil(lo));
        linear(n, n.div_ceil(lo), (7 * depth(w) + 12) * w * layers, 0, 500)
    }

    /// Like cost(), assuming the given grid.
    pub fn cost_at(self, r: usize) -> Cost {
        let mut src = Cost::default();
        let dest = self.charge(r, |_, _, c| src = c);
        dest + src
    }

    /// Direct cost; any gather source charge billed to shared
    /// (column, rank?, grid) instead.
    pub(crate) fn charge(self, r: usize, pay_src: impl FnOnce(Col, bool, Cost)) -> Cost {
        let n = self.n();
        let w = self.w();
        let blocks = n.div_ceil(r);
        let op = self.op();
        let base = Cost::new(70, 128);
        base + match op {
            Op::Lookup(t, x) if self.piggy().is_some() => {
                let b = bits(t.n() + 1);
                linear(
                    n,
                    blocks,
                    22 * w + 30 * b + 3 * x.w() + 8,
                    0,
                    150 + 30 * depth(w + b) + 40 * b,
                )
            }
            Op::Lookup(t, x)
                if n <= t.n() && depth(n) <= x.w() && matches!(x.op(), Op::Index(..)) =>
            {
                // Span shortcut; verifies indices (index work shared?).
                linear(n, blocks, 10 * x.w() + 2, 0, 500)
            }
            Op::Lookup(t, x) => gather(n, t.n(), w, x.w(), r, |c| pay_src(t, false, c)),
            Op::Rank(_, t, _) => gather(n, t.n() + 1, 2 * t.w(), w, r, |c| pay_src(t, true, c)),
            Op::Index(..) => linear(n, blocks, 45 * w + 200, 0, 1500),
            Op::Cat(x, y) => {
                let shift = if x.n() % r != 0 { realign(y.n(), w, r) } else { Cost::default() };
                linear(n, blocks, 0, 0, 0) + shift
            }
            Op::Drop(off, _, x) => {
                let shift = if n > 0 && (off % r != 0 || n % r != 0 && off + n < x.n()) {
                    // Can slice a full input block even for a short output.
                    let volume = if off % r == 0 { r } else { n.max(r) };
                    if off % r + n <= r || off % r == 0 {
                        linear(x.n().min(r), 1, (5 * depth(w) + 5) * w, 0, 350)
                    } else {
                        realign(volume.min(x.n()), w, r)
                    }
                } else {
                    Cost::default()
                };
                linear(n, blocks, 0, 0, 0) + shift
            }
            Op::Data(d) if d.one_chunk() && blocks > 1 => {
                linear(n, blocks, 70 * w * depth(blocks), 0, 500)
            }
            Op::Data(_) => {
                // packed leaves and concatenation tree
                linear(n, blocks * (1 + depth(blocks)), w, 0, 90)
            }
            Op::Lit(..) => {
                // All blocks identical except tail. Some inter-block reuse.
                let (k, b, t) = point(&op, w);
                linear(n.min(2 * r), blocks.min(2), k, b, t) + linear(n, blocks, k / 3, b, t / 5)
            }
            _ => {
                let (k, b, t) = point(&op, w);
                linear(n, blocks, k, b, t)
            }
        }
    }
}

impl Goal {
    /// Direct backend goal costs; Sorted counts preparing a dictionary.
    pub fn cost_at(self, r: usize) -> Cost {
        let n = self.col().n();
        match self {
            Goal::All(_) => linear(n, n.div_ceil(r).max(1), 3, 0, 150),
            Goal::Sorted(c) => {
                let n = n + 1;
                linear(n, n.div_ceil(r), 55 * c.w() + 4, 0, 700)
                    + linear(n.min(r), 1, 150 * c.w(), 0, 2500)
            }
        }
    }
}

fn linear(n: usize, blocks: usize, k: usize, b: usize, t: usize) -> Cost {
    let blocks = blocks as u128;
    let bits = n as u128 * k as u128 + blocks * b as u128;
    Cost::large(bits / 6200 + blocks * (120 + t as u128 * 2), bits / 8000 + blocks * 350)
}

fn realign(n: usize, w: usize, r: usize) -> Cost {
    if n == 0 {
        return Cost::default();
    }
    linear(n, n.div_ceil(r), 12 * w + 1, 0, 100) + linear(n.min(r), 1, 165 * w, 0, 600)
}

// Approximation between fully global random and partially local cases.
// Shared charge: scan, tag, compact touched source rows. We assume a
// full pass regardless of requests (high e.g. if few blocks touched).
// The remaining charge aims to model routing tile batches, splitting,
// assembling, and permuting to destinations. Can be high for local
// requests; ignores possible coalescing of tiny destinations.
fn gather(n: usize, m: usize, w: usize, k: usize, r: usize, pay: impl FnOnce(Cost)) -> Cost {
    if n == 0 {
        return Cost::default();
    }
    let dst = n.div_ceil(r);
    let src = m.div_ceil(r);
    let comm = (w + bits(m) + 4) as u128;
    let h = depth(r) as u128;
    let cost = |bits: u128, tiles: u128, blocks: usize, rows: usize| {
        Cost::large(
            bits / 7000 + tiles * 800 + blocks as u128 * (800 + 20 * h * h),
            bits / 8000 + rows as u128 * 2 + tiles * 1800 + blocks as u128 * 6000,
        )
    };
    pay(cost(comm * (m as u128) * 320, 0, src, m));

    let index = (k as u128) * 80;
    let d = depth(src) as u128;
    let tiles = (src as u128 * dst as u128).min(n as u128);
    cost(n as u128 * (comm * (650 + 75 * d) + index), tiles, dst, n)
}
