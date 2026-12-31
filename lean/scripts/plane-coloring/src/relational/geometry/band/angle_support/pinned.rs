//! Pinned sweep, with optional parallel track per endpoint. Uses compressed
//! pair matrices indexed by phase comparison PRE/EQ/POST.

use super::marks::{Oblig, bits128};
use super::*;

/// Pinned sweep. If `rounds > 0`, calls init with a sorted subset of input
/// symbol indices to get an initial pair relation restricted to that
/// subset. Otherwise (or in the early steps) only sweeps around pin A.
pub fn pin(cat: &Catalog, input: Pin, init: impl FnOnce(&[usize]) -> Relation) -> Out {
    run(cat, input, init, &mut ())
}

pub(super) enum Trim {
    Mark,
    Serial,
    Para(usize),
    Diag,
}

pub(super) enum Pair {
    Joint,
    Init,
    Serial,
    Para(usize),
    Mark,
    Meet,
}

pub(super) type EchoRef<'a> = Option<&'a [(u32, Zone)]>;

/// Callback after each atomic update. The changed information:
///   trim: live symbols among previously live
///   pair: relation
///   Para variants: also beats in the given track
/// Pairs projected/restricted when a symbol dies implicitly stay dead.
/// When all symbols die, that also suffices (all outputs dead).
pub(super) trait TracePin {
    fn replay(&self) -> bool {
        false
    }
    fn warm(&self) -> bool {
        false
    }
    /// Replay-only shortcut when further restrictions aren't needed.
    fn done(&self) -> bool {
        false
    }
    fn trim(&mut self, _kind: Trim, _old: &[usize], _live: &[bool], _echo: EchoRef) {}
    fn pair(&mut self, _kind: Pair, _old: &[usize], _rel: &Relation, _echo: EchoRef) {}
}

impl TracePin for () {}

pub(super) fn run(
    cat: &Catalog,
    input: Pin,
    init: impl FnOnce(&[usize]) -> Relation,
    trace: &mut impl TracePin,
) -> Out {
    let mut state = State {
        old: (0..input.z.len()).collect(),
        z: input.z.to_vec(),
        serial: serial_setup(cat, input),
        marks: Oblig::pin(cat, input),
        tracks: input.ends.iter().map(|_| None).collect(),
    };
    state.trim(cat, input, vec![true; input.z.len()], trace);

    let rel = if input.rounds == 0 || trace.done() {
        None
    } else {
        let mut rel = init(&state.old);
        assert_eq!(rel.n, state.old.len());
        cap_pairs(&mut rel, input.n, &state.z);
        trace.pair(Pair::Init, &state.old, &rel, None);
        if trace.warm() {
            state.warmup(cat, input, &mut rel, trace);
        }
        for _ in 0..input.rounds {
            if rel.n == 0 || trace.done() {
                break;
            }
            state.round(cat, input, &mut rel, trace);
        }
        Some(rel)
    };
    Out { old: state.old, rel }
}

/// A very small stock packing of gap comparisons is used here. For row
/// symbol x and column symbol y, the possible phase relation of x to y is
/// limited by layers. Equal phase and slot means the same symbol, not just
/// compatible symbols.
fn cap_pairs(rel: &mut Relation, n: usize, z: &[Zone]) {
    assert!(n == 2 || n == 4);
    for (j, rows) in rel.batch.iter_mut().enumerate() {
        let mut ok = [[[Set::ZERO; 3]; 6]; 4];
        for (i, y) in z[j * B..].iter().take(B).enumerate() {
            for l in 0..n {
                for s in 0..6 {
                    let block = &mut ok[l][s];
                    if l < y.layer || (l == y.layer && l % 2 == 0) {
                        block[PRE].add(i);
                    }
                    if l == y.layer && s != y.slot {
                        block[EQ].add(i);
                    }
                    if l > y.layer || (l == y.layer && l % 2 == 0) {
                        block[POST].add(i);
                    }
                }
            }
        }
        for (i, (row, x)) in rows.iter_mut().zip(z).enumerate() {
            let mut allow = ok[x.layer][x.slot];
            if i / B == j {
                allow[EQ].add(i % B);
            }
            for k in 0..3 {
                row[k] = row[k] & allow[k];
            }
        }
    }
}

struct State {
    old: Vec<usize>,
    z: Vec<Zone>,
    serial: Serial,
    marks: Oblig,
    tracks: Vec<Option<Parallel>>,
}

impl State {
    /// Unconditional viability: trim paths with no distinguished column,
    /// anchored at the pin.
    fn trim(
        &mut self,
        cat: &Catalog,
        input: Pin,
        mut live: Vec<bool>,
        trace: &mut impl TracePin,
    ) -> Option<Vec<usize>> {
        fn count(x: &[bool]) -> usize {
            x.iter().map(|b| *b as usize).sum()
        }
        let mut size = count(&live);
        while size > 0 {
            trim_ways(self.serial.n, self.serial.w.iter().copied(), &mut live);
            trace.trim(Trim::Serial, &self.old, &live, None);

            let mut need = self.marks.need;
            for (&b, &hit) in live.iter().zip(&self.marks.hit) {
                if b {
                    need &= !hit;
                }
            }
            if need != 0 {
                live.fill(false);
                trace.trim(Trim::Mark, &self.old, &live, None);
                size = 0;
                break;
            }
            for (i, track) in self.tracks.iter_mut().enumerate() {
                if input.ends[i].track.is_none() {
                    continue;
                }
                let tr = track.get_or_insert_with(|| {
                    assert_eq!(self.old.len(), input.z.len());
                    Parallel::new(cat, input, input.ends[i], &live)
                });
                tr.trim(&mut live);
                trace.trim(Trim::Para(i), &self.old, &live, Some(&tr.echo));
                if tr.echo.is_empty() {
                    break;
                }
            }
            let cur = count(&live);
            if cur == size {
                break;
            }
            size = cur;
        }
        if size != 0 {
            for tr in self.tracks.iter_mut().flatten() {
                tr.pulse.states();
            }
        }
        if size == live.len() {
            return None;
        }
        flags(&mut self.old, &live);
        flags(&mut self.z, &live);
        flags(&mut self.serial.w, &live);
        flags(&mut self.marks.hit, &live);
        for tr in self.tracks.iter_mut().flatten() {
            flags(&mut tr.via, &live);
        }
        Some((0..live.len()).filter(|&i| live[i]).collect())
    }

    fn round(&mut self, cat: &Catalog, input: Pin, rel: &mut Relation, trace: &mut impl TracePin) {
        self.serial.press(rel, false);
        trace.pair(Pair::Serial, &self.old, rel, None);
        for (i, track) in self.tracks.iter_mut().enumerate() {
            if let Some(tr) = track {
                tr.press(&self.z, rel);
                trace.pair(Pair::Para(i), &self.old, rel, Some(&tr.echo));
            }
        }
        // During certificate generation, for joint sweeps, we can afford
        // a little more frequent trimming. Replay needn't be identical,
        // as long as it still finds losses used by callers. This also
        // changes ordering heuristically for cheaper dependencies.
        let eager = input.joint.is_some() && trace.replay();
        self.column_check(cat, input, rel, trace, eager);
        if input.joint.is_some() {
            // In replay try an intermediate, weaker joint sweep first.
            for reset in [true, false] {
                if reset && !eager {
                    continue;
                }
                joint::press(input, &self.old, rel, reset);
                trace.pair(Pair::Joint, &self.old, rel, None);
                if eager {
                    self.diag(cat, input, rel, trace);
                    self.column_check(cat, input, rel, trace, true);
                } else {
                    self.meet(rel, trace);
                }
            }
        }
        self.diag(cat, input, rel, trace);
    }

    fn column_check(
        &mut self,
        cat: &Catalog,
        input: Pin,
        rel: &mut Relation,
        trace: &mut impl TracePin,
        eager: bool,
    ) {
        press_marks(&self.marks, rel);
        trace.pair(Pair::Mark, &self.old, rel, None);
        if eager {
            self.diag(cat, input, rel, trace);
        }
        self.meet(rel, trace);
    }

    /// Replay-only prelude: try to obtain early losses with just
    /// local cut witnesses.
    fn warmup(&mut self, cat: &Catalog, input: Pin, rel: &mut Relation, trace: &mut impl TracePin) {
        for serial in [true, true, false, false] {
            if rel.n == 0 || trace.done() {
                break;
            }
            if serial {
                self.serial.press(rel, true);
                trace.pair(Pair::Serial, &self.old, rel, None);
            } else {
                joint::press(input, &self.old, rel, true);
                trace.pair(Pair::Joint, &self.old, rel, None);
            }
            self.diag(cat, input, rel, trace);
            self.column_check(cat, input, rel, trace, true);
        }
    }

    fn meet(&self, rel: &mut Relation, trace: &mut impl TracePin) {
        rel.meet();
        trace.pair(Pair::Meet, &self.old, rel, None);
    }

    fn diag(&mut self, cat: &Catalog, input: Pin, rel: &mut Relation, trace: &mut impl TracePin) {
        let live: Vec<_> = (0..rel.n).map(|i| rel.get(i, i, EQ)).collect();
        trace.trim(Trim::Diag, &self.old, &live, None);
        if let Some(indices) = self.trim(cat, input, live, trace) {
            *rel = rel.restrict(&indices);
        }
    }
}

/// Mark viability of a column. Basic asks for any hit in the column.
/// Twice asks for a different angle from the anchor; odd asks for different phase.
fn press_marks(m: &Oblig, rel: &mut Relation) {
    for (j, batch) in rel.batch.iter_mut().enumerate() {
        let mut seen = [Set::ZERO; 128];
        for (i, (&hit, row)) in m.hit.iter().zip(batch.iter()).enumerate() {
            let odd = row[PRE] | row[POST];
            bits128(hit & m.odd, |k| seen[k] = seen[k] | odd);
            let w = odd | row[EQ];
            bits128(hit & !(m.twice | m.odd), |k| seen[k] = seen[k] | w);
            let mut eq = row[EQ];
            if i / B == j {
                eq.del(i % B);
            }
            let two = odd | eq;
            bits128(hit & m.twice, |k| seen[k] = seen[k] | two);
        }
        let mut ok = Set::ONE;
        bits128(m.need, |k| ok = ok & seen[k]);
        for row in batch {
            for b in row {
                *b = *b & ok;
            }
        }
    }
}

/// Single reachability instance. Seed arcs marked vital.
fn trim_ways(n: usize, ways: impl Iterator<Item = Way> + Clone, live: &mut [bool]) {
    let mut f = vec![false; n];
    let mut b = f.clone();
    let mut edges = vec![];
    for (w, &keep) in ways.clone().zip(live.iter()) {
        if keep {
            if w.vital {
                f[w.b] = true;
                b[w.a] = true;
            } else if w.a != w.b {
                edges.push((w.a, w.b));
            }
        }
    }
    loop {
        let mut change = false;
        for &(l, r) in &edges {
            change |= f[l] & !f[r];
            f[r] |= f[l];
        }
        if !change {
            break;
        }
    }
    loop {
        let mut change = false;
        for &(l, r) in edges.iter().rev() {
            change |= !b[l] & b[r];
            b[l] |= b[r];
        }
        if !change {
            break;
        }
    }
    for (w, keep) in ways.zip(live) {
        *keep &= f[w.a] && b[w.b];
    }
}

/// Serial track: its alphabet is the symbol set. A key consists of the
/// layer/slot of a nearby open phase, and a quiet reading at each endpoint.
struct Serial {
    n: usize,
    w: Vec<Way>,
}

fn serial_setup(cat: &Catalog, input: Pin) -> Serial {
    let mut map = HashMap::new();
    let w = input
        .z
        .iter()
        .enumerate()
        .map(|(i, &z)| {
            let mut key = |zone: Zone, side: bool| {
                let mut code = zone.index() as u64;
                for e in input.ends {
                    let q = cat.quiet[e.t][e.p[i]][(side ^ e.rev) as usize];
                    code = (code << 12) | q as u64;
                }
                let n = map.len();
                *map.entry(code).or_insert(n)
            };
            Way {
                a: key(z.start(), false),
                b: key(z.next(input.n), true),
                end: z.end(input.n),
                vital: z.end(input.n) && z.slot == 0,
            }
        })
        .collect();
    Serial { n: map.len(), w }
}

impl Serial {
    fn press(&self, rel: &mut Relation, reset: bool) {
        // Group equal ways; avoids rechecking many possible pipe readings.
        let mut groups = BTreeMap::new();
        for (i, &w) in self.w.iter().enumerate() {
            groups.entry(w).or_insert_with(Vec::new).push(i);
        }
        for (j, batch) in rel.batch.iter_mut().enumerate() {
            // State doubles per phase side of the column anchor. src/dst
            // reset the side when crossing the last phase.
            let mut f = vec![Set::ZERO; 2 * self.n];
            let mut b = f.clone();
            for (k, w) in self.w[j * B..].iter().take(B).enumerate() {
                if batch[j * B + k][EQ].get(k) {
                    f[w.dst(EQ)].add(k);
                    b[w.src(EQ)].add(k);
                }
            }
            let mut edges = vec![];
            for (w, xs) in &groups {
                let mut total = Block::default();
                for &i in xs {
                    for k in 0..3 {
                        total[k] = total[k] | batch[i][k];
                    }
                }
                for k in 0..3 {
                    let (a, d) = (w.src(k), w.dst(k));
                    if a != d && total[k].any() {
                        // For softer eliminations in replay, let arcs at
                        // a clock boundary (pin or column) act as seeds.
                        if reset && (w.end || k == EQ) {
                            f[d] = f[d] | total[k];
                            b[a] = b[a] | total[k];
                        }
                        edges.push(Edge { a, b: d, w: total[k] });
                    }
                }
            }
            flood(&mut f, &mut b, &edges);
            for (w, xs) in &groups {
                let allow: Block = from_fn(|k| f[w.src(k)] & b[w.dst(k)]);
                for &i in xs {
                    for k in 0..3 {
                        batch[i][k] = batch[i][k] & allow[k];
                    }
                }
            }
        }
    }
}

/// Parallel track. Arcs, states here normalized in pin A clock.
/// Labels ("notes") consist of a zone and the pipe at this endpoint.
struct Parallel {
    pulse: Pulse<6>,
    echo: Vec<(u32, Zone)>,
    notes: usize,
    via: Vec<u16>,
}

impl Parallel {
    fn new(cat: &Catalog, input: Pin, end: End, live: &[bool]) -> Self {
        let n = input.n;
        let w = cat.ways(end.t);
        let nil = u16::MAX;
        let ps = ty(end.t).p.len();
        let mut lookup = vec![[nil; 24]; ps];
        let mut ok = vec![0u32; ps];
        let mut notes = 0;
        let via = end
            .p
            .iter()
            .enumerate()
            .map(|(j, &p)| {
                let z = input.z[j];
                let k = z.slot * n + z.layer;
                if live[j] {
                    ok[p] |= 1 << k;
                }
                if lookup[p][k] == nil {
                    lookup[p][k] = short(notes);
                    notes += 1;
                }
                lookup[p][k]
            })
            .collect();
        let states = w.states.len();
        let step = if end.rev { 5 } else { 1 };
        let two: Vec<_> = ok.iter().map(|&m| (m as u64) << (6 * n) | m as u64).collect();
        let shift = from_fn::<_, 6, _>(|i| (i * step % 6) * n);

        let mut pulse = Pulse { n: states * (n / 2), e: vec![] };
        let mut echo = vec![];
        let mut pairs = vec![];
        let mut endpoints = [0u16; 2];
        let mut union = 0u32;

        let mut flush = |endpoints: [u16; 2], union, pairs: &[(u32, u32)]| {
            let before = &w.rot[endpoints[end.rev as usize] as usize];
            let after = &w.rot[endpoints[(!end.rev) as usize] as usize];
            for bit in bits(union as u64) {
                let z = Zone { layer: bit % n, slot: bit / n };
                let last = z.end(n);
                // Index in the representative of the slot at the reference
                // phase. Crossing clock end sends old slot i to i+1.
                let j0 = ((6 - z.slot) * step) % 6;
                let j1 = if last { (j0 + 6 - step) % 6 } else { j0 };
                let way = Way {
                    a: (z.layer / 2) * states + before[j0] as usize,
                    b: ((z.layer + 1) % n / 2) * states + after[j1] as usize,
                    end: last,
                    vital: true,
                };
                for &(id, mask) in pairs {
                    if mask >> bit & 1 == 0 {
                        continue;
                    }
                    let tune = w.recs[id as usize].tune;
                    let y =
                        from_fn(|s| lookup[tune[(j0 + s * step) % 6] as usize][s * n + z.layer]);
                    pulse.e.push(Arc { way, y });
                    echo.push((id, z));
                }
            }
        };
        for &id in end.track.unwrap() {
            let rec = &w.recs[id as usize];
            let mut mask = ok[rec.tune[0] as usize];
            for i in 1..6 {
                mask &= (two[rec.tune[i] as usize] >> shift[i]) as u32;
            }
            if mask != 0 {
                if rec.st != endpoints {
                    if union != 0 {
                        flush(endpoints, union, &pairs);
                    }
                    pairs.clear();
                    union = 0;
                    endpoints = rec.st;
                }
                pairs.push((id, mask));
                union |= mask;
            }
        }
        if union != 0 {
            flush(endpoints, union, &pairs);
        }

        Self { pulse, echo, notes, via }
    }

    fn trim(&mut self, live: &mut [bool]) {
        let mut good = vec![false; self.notes];
        for (&n, &b) in self.via.iter().zip(live.iter()) {
            good[n as usize] |= b;
        }
        let mut keep: Vec<_> =
            self.pulse.e.iter().map(|e| e.y.iter().all(|&i| good[i as usize])).collect();
        let ways = self.pulse.e.iter().map(|e| Way { vital: e.way.end, ..e.way });
        trim_ways(self.pulse.n, ways, &mut keep);
        flags(&mut self.pulse.e, &keep);
        flags(&mut self.echo, &keep);

        good.fill(false);
        for arc in &self.pulse.e {
            for n in arc.y {
                good[n as usize] = true;
            }
        }
        for (&n, b) in self.via.iter().zip(live) {
            *b &= good[n as usize];
        }
    }

    fn press(&mut self, z: &[Zone], rel: &mut Relation) {
        let mut saw = vec![0u8; self.pulse.e.len()];
        for (j, batch) in rel.batch.iter_mut().enumerate() {
            let mut mat = vec![Block::default(); self.notes];
            for (&n, row) in self.via.iter().zip(batch.iter()) {
                let v = &mut mat[n as usize];
                for k in 0..3 {
                    v[k] = v[k] | row[k];
                }
            }
            let mut slots = [Set::ZERO; 6];
            for (i, x) in z[j * B..].iter().take(B).enumerate() {
                slots[x.slot].add(i);
            }
            self.pulse.test(&mut mat, |i, block| {
                if saw[i] != 63 && block[EQ].any() {
                    for k in 0..6 {
                        if (block[EQ] & slots[k]).any() {
                            saw[i] |= 1 << k;
                        }
                    }
                }
            });
            for (&n, row) in self.via.iter().zip(batch.iter_mut()) {
                let v = &mat[n as usize];
                for k in 0..3 {
                    row[k] = row[k] & v[k];
                }
            }
        }
        let keep: Vec<_> = saw.into_iter().map(|w| w == 63).collect();
        flags(&mut self.pulse.e, &keep);
        flags(&mut self.echo, &keep);
    }
}

pub mod narrow;

/// Search cheaply: stop at a prefix of the replay warmup schedule.
/// (This is only used in discovering losses, not replaying.)
pub fn probe(
    cat: &Catalog,
    input: Pin,
    init: impl FnOnce(&[usize]) -> Relation,
    cap: usize,
) -> Vec<usize> {
    assert!(input.joint.is_some() && cap <= 4);
    struct Budget(usize);
    impl TracePin for Budget {
        fn warm(&self) -> bool {
            true
        }
        fn done(&self) -> bool {
            self.0 == 0
        }
        fn pair(&mut self, kind: Pair, _: &[usize], _: &Relation, _: EchoRef) {
            if matches!(kind, Pair::Meet) {
                self.0 -= 1;
            }
        }
    }
    run(cat, input, init, &mut Budget(cap)).old
}
