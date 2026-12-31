use super::*;
use crate::band_claims::Builder;
use crate::geometry::band::RANK_W;
use crate::joins::{
    cover::{Cover, Shape},
    factor::{Engine, Rel, Step},
};
use std::{array, collections::HashMap};

/// Waiver kinds. Before and after signature (L,R), ray (Y,Z),
/// expiration date, exceptions for the adjacent pair.
const COUNT: usize = 6;
const LEFT: usize = 0;
const RIGHT: usize = 1;
const EARLY: usize = 2;
const LATE: usize = 3;
const DATE: usize = 4;
const ADJ: usize = 5;

/// Also use the first four labels as cut-check kinds, according to
/// the required positive: backwards-red, forwards-red, left target,
/// right target.
const CELL: usize = GAP + GAP;
const PERIOD: usize = 2;
const REGION: usize = PERIOD + SP;
const PAGE: usize = REGION + GAP;
const NPAGES: usize = (1 << PAGE) - 1;
const BITS: usize = 6;
const WORD: usize = 1 << BITS;

/// Native labels fit in usize; waiver bitmaps use u64 words.
fn ceil(n: usize) -> usize {
    n.div_ceil(WORD)
}
fn bitset(mask: &[u64], i: usize) -> bool {
    mask[i / WORD] & (1 << (i % WORD)) != 0
}
fn setbit(mask: &mut [u64], i: usize) {
    mask[i / WORD] |= 1 << (i % WORD)
}

fn table(w: usize, xs: impl IntoIterator<Item = usize>) -> Table {
    let mut c = Column::new(w);
    for x in xs {
        c.push(&Bv::new(w, x));
    }
    Table::intern(c)
}

fn shift(a: usize) -> usize {
    (a + 2) % 12
}
fn page(region: usize, slot: usize) -> usize {
    (region << GAP) + slot
}

mod layout;
use layout::*;

fn sub(kind: usize, zone: usize, gap: usize) -> usize {
    (kind << CELL) + page(zone, gap)
}

const SUBKEY: usize = 2 + CELL;

/// Self-contained masks for every task, in layers. The encoding is part
/// of the proposition; no need prove wellformedness separately.
pub(super) struct Code {
    pub(super) n: usize,
    pub(super) syms: Table,
    pub(super) ranks: Table,

    keys: Table, // sparse layer keys
    pointers: Table,
    bitmaps: Table,
    layout: CodeLayout,
    calendar: Calendar,
    d: Tm,

    edges: Table, // JWL keys
    dates: Table, // JWL expiration
}

#[derive(Default)]
struct BitmapPool {
    offsets: HashMap<Vec<u64>, usize>,
    data: Vec<usize>,
}

impl BitmapPool {
    /// Pointer 0: absent (all zero). Pointer 1: whole layer.
    fn put(&mut self, mask: Vec<u64>) -> usize {
        if mask.iter().all(|&x| x == 0) {
            return 0;
        }
        if mask.iter().all(|&x| x == !0) {
            return 1;
        }
        if let Some(&k) = self.offsets.get(&mask) {
            return k;
        }
        if self.data.is_empty() {
            self.data.resize(2, 0);
        }
        let k = self.data.len();
        self.data.extend(mask.iter().map(|&x| x as usize));
        self.offsets.insert(mask, k);
        k
    }
}

fn layers(layout: &Layout, region: usize, masks: &Masks) -> BTreeMap<usize, Vec<u64>> {
    let mut sets = BTreeMap::new();
    for (kind, ys) in [(EARLY, &masks.left), (LATE, &masks.right)] {
        for &v in ys {
            let y = (v as usize) >> GAP;
            let g = (v as usize) % (1 << GAP);
            let slot = adjacency().rays[y].d;
            let a = page(region, slot);
            let set =
                sets.entry(sub(kind, slot, g)).or_insert_with(|| vec![0; layout.pages[a].words()]);
            setbit(set, layout.pages[a].ray(y));
        }
    }
    for &v in &masks.red {
        let k = v as usize;
        let kind = k & 1;
        let sig = (k >> 1) as u16;
        let flag = (k >> 17) & 7;
        let wild = flag == 7;
        let zone = if wild { (sig & 7) as usize } else { flag };
        let gap = k >> 20;

        // Signatures not on any edge needn't actually be tracked.
        let sigs = &layout.pages[page(region, zone)].sigs;
        let set = sets.entry(sub(kind, zone, gap)).or_insert_with(|| vec![0; ceil(sigs.len())]);
        if wild {
            set.fill(!0);
        } else if let Ok(j) = sigs.binary_search(&sig) {
            setbit(set, j);
        }
    }

    // Also use whole-layer marker if all signatures covered.
    for (&s, set) in &mut sets {
        if (s >> CELL) < 2 {
            let zone = (s >> GAP) % (1 << GAP);
            let n = layout.pages[page(region, zone)].sigs.len();
            if set.iter().map(|x| x.count_ones() as usize).sum::<usize>() == n {
                set.fill(!0);
            }
        }
    }
    sets
}

fn bit(mask: Tm, i: Tm) -> Tm {
    mask.lshr(i).resize(1)
}
fn block(label: Tm) -> Tm {
    label.extract(BITS, label.w() - BITS)
}
fn ksub(kind: Tm, zone: Tm, gap: Tm) -> Tm {
    kind.app(zone.app(gap))
}

impl Code {
    pub(super) fn new(inst: &Instance, adj: (Table, Table), tasks: Tasks) -> Self {
        let (edges, dates) = adj;
        let calendar = Calendar::new(edges, dates, &tasks);
        let layout = Layout::new(&calendar.pages(edges, dates));
        let mut pool = BitmapPool::default();
        let mut keys = vec![];
        let mut pointers = vec![];

        let n = tasks.0.len();
        let syms = Table::lit(Column::from_fn(SYM, n, |i| tasks.0[i].0.sym.clone()));
        let ranks = table(RANK_W, tasks.0.iter().map(|(t, _)| t.rank as usize));
        for (ix, (task, masks)) in tasks.0.into_iter().enumerate() {
            let region = calendar.region(ix, task.sym.resize(SP).to_usize());
            for (s, mask) in layers(&layout, region, &masks) {
                let ptr = pool.put(mask);
                if ptr != 0 {
                    keys.push((ix << SUBKEY) + s);
                    pointers.push(ptr);
                }
            }
        }
        eprintln!("joint {} layers on {} edges", keys.len(), edges.n());
        Self {
            n,
            syms,
            ranks,
            edges,
            dates,
            keys: table(bits(n) + SUBKEY, keys),
            pointers: table(bits(pool.data.len()).max(1), pointers),
            bitmaps: table(WORD, pool.data),
            calendar,
            layout: layout.code(),
            d: d(inst, Tm::var(RAY, 0)),
        }
    }

    pub(super) fn rank(&self, i: Tm) -> Tm {
        self.ranks.row(i)
    }
    pub(super) fn sym(&self, i: Tm) -> Tm {
        self.syms.row(i)
    }

    fn ptr(&self, key: Tm) -> Tm {
        self.keys.has(key).mux(self.pointers.row(self.keys.rank(key)), Tm::zero(self.pointers.w()))
    }

    fn word(&self, ptr: Tm, block: Tm) -> Tm {
        let w = ptr.w();
        ptr.eqb(Tm::zero(w)).mux(
            Tm::zero(WORD),
            ptr.eqb(Tm::nat(w, 1)).mux(Tm::ones(WORD), self.bitmaps.row(ptr.add(block.resize(w)))),
        )
    }

    fn sp(&self, ix: Tm) -> Tm {
        self.sym(ix).resize(SP)
    }
    fn period(&self, ix: Tm) -> Tm {
        self.calendar.period.row(ix)
    }
    fn region(&self, ix: Tm) -> Tm {
        self.period(ix).app(self.sp(ix))
    }

    fn ray(&self, ix: Tm, y: Tm) -> Tm {
        self.layout.encode.row(y.app(self.period(ix)))
    }
    fn sig(&self, ix: Tm, zone: Tm, state: Tm) -> Tm {
        let area = self.region(ix).app(zone);
        self.layout
            .sigs
            .rank(area.app(state.resize(16)))
            .sub(self.layout.sig_base.row(area))
            .resize(self.layout.sig_w)
    }

    fn member(&self, key: Tm, label: Tm) -> Tm {
        bit(self.word(self.ptr(key), block(label)), label.resize(BITS))
    }

    pub(super) fn target(&self, i: Tm, right: bool, gap: Tm, y: Tm) -> Tm {
        let slot = self.d.at(y);
        let kind = Tm::nat(2, if right { LATE } else { EARLY });
        self.member(i.app(ksub(kind, slot, gap)), self.ray(i, y))
    }

    fn cells(state: Tm) -> [Tm; 2] {
        [state.extract(16, 3).resize(GAP), state.extract(19, 3).resize(GAP)]
    }

    pub(super) fn red(&self, i: Tm, fwd: Tm, state: Tm) -> Tm {
        let [zone, gap] = Self::cells(state);
        self.member(i.app(ksub(fwd.resize(2), zone, gap)), self.sig(i, zone, state))
    }
}

/// The possible shapes of angular steps; tiny.
#[derive(Clone, Copy)]
struct GeoRow {
    x: usize, // anchor slot
    y: usize, // earlier ray slot
    g: usize, // earlier ray gap
    kind: usize,
}

impl GeoRow {
    fn left(self) -> (usize, usize) {
        (cell(self.y, false), cell(self.g, false))
    }
    fn right(self) -> (usize, usize) {
        (cell(self.y, true), cell(self.g, true))
    }

    fn selected(self) -> usize {
        let (zone, gap) = match self.kind {
            LEFT => self.left(),
            RIGHT => self.right(),
            EARLY => (self.y, self.g),
            LATE => (shift(self.y), shift(self.g)),
            _ => unreachable!(),
        };
        sub(self.kind, zone, gap)
    }
}

fn geom() -> Vec<GeoRow> {
    // Single pin. Convert gap-from-pin to indices used in replay.
    fn z(d: usize) -> usize {
        if d % 2 == 0 { 6 + d / 2 } else { (d / 2 + 1) % 6 }
    }
    let geo = Geo::new(2, None);
    let mut out = vec![];
    for x in 0..12 {
        assert_eq!(geo.pin(z(x)), x);
        for y in 0..12 {
            for g in 0..12 {
                if geo.ok(z(x), g, z(y)) {
                    for kind in 0..4 {
                        out.push(GeoRow { x, y, g, kind });
                    }
                }
            }
        }
    }
    out
}

/// Dense by (page, label).
struct Segments {
    offset: Table,
    values: Table,
}
impl Segments {
    fn new(w: usize, x: Vec<Vec<usize>>) -> Self {
        let mut offsets = vec![];
        let mut data = vec![];
        for values in x {
            offsets.push(data.len());
            data.extend(values);
        }
        Self { offset: table(bits(data.len()), offsets), values: table(w, data) }
    }

    fn get(&self, page: Tm, label: Tm) -> Tm {
        self.values.row(self.offset.row(page).add(label.resize(self.offset.w())))
    }
}

/// Cover data for the proofs.
struct Proposal {
    cover: Cover<COUNT>,
    /// packet indices proposed, in candidate row order below
    packets: Table,
    /// skips pages with no edges
    used: Table,
    dates: Segments,
    /// exceptions map to (y,z)
    exceptions: Segments,
}

mod propose;
mod verify;

pub(super) fn prove(ctx: &Context, c: &Code, b: &Builder, e: &mut Engine) -> Step {
    verify::check(ctx, c, b, e)
}
