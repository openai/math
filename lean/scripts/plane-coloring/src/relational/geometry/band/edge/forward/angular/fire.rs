//! Select cheap seeds amongst proposed direct symbol losses. Only used
//! for the bare joint_reachability solver. Here "cheap" means using few expensive
//! subproofs; we try to 'light a fire' of arc inconsistency from a few
//! joint_reachability losses. Like `sat::ac` this uses watched supports for the cheap
//! AC challenges; here on an individual row with a fixed pair bound.
use super::*;

const FIRE: &str = "+";

pub(super) fn options(arg: Option<&&str>) -> Option<Options> {
    let rest = (*arg?).strip_prefix(FIRE)?;
    Some(Options((!rest.is_empty()).then(|| rest.parse().unwrap())))
}

#[derive(Clone, Copy)]
pub(super) struct Options(Option<I>);

pub(super) struct Burns {
    record: Option<Record>,
    k: L,
    raw: I,
    levels: Vec<Vec<(u32, Need)>>,
    dead: bool, // via zero zone exhaustion
}

/// Static support hypergraph for AC on one row, given an initial
/// pair bound. Store witness sets as intersections of
///  - a bucket (symbols in zone j, meeting exit key, or bearing mark)
///  - those compatible with x, occasionally insisting the phase
///    comparison be particular.

#[derive(Clone, Copy)]
struct Symbol {
    d: u8,
    exits: [u16; 2],
    marks: u64, // questions not self-discharged
}
// Candidate bucket. Sorted sparse list of nonempty packets.
struct Bucket(Need, Vec<(Set, u16)>);
impl Bucket {
    fn add(&mut self, w: I) {
        if self.1.last().map(|t| t.1 as I) != Some(w / B) {
            self.1.push((Set::ZERO, short(w / B)));
        }
        self.1.last_mut().unwrap().0.add(w % B);
    }
}

struct Problem<'a> {
    sym: Vec<Symbol>,
    bucket: Vec<Bucket>,
    mark0: I,
    rel: &'a Relation,
    boundary: Vec<Set>,
}

// interior cell before/after d.
fn cell(d: I, r: I) -> I {
    if d & 1 == 1 || r == 1 { d / 2 } else { (d / 2 + 5) % 6 }
}

impl<'a> Problem<'a> {
    fn new(i: &Input, rel: &'a Relation) -> Self {
        let tones: Vec<_> = i.ray.iter().map(|&x| arc::quiet(book().sp[i.k.sp], x)).collect();
        let mut index = vec![None; 12 * 256];
        let exit = |cell: I, tone: I, r: I| tone * 12 + cell * 2 + r;
        let mut bucket: Vec<_> = (0..12).map(|j| Bucket(j, vec![])).collect();
        let sym = i
            .ray
            .iter()
            .enumerate()
            .map(|(x, y)| {
                let exits = from_fn(|r| {
                    let ix = exit(cell(y.d, r), tones[x][r], r);
                    *index[ix].get_or_insert_with(|| {
                        let n = bucket.len();
                        bucket.push(Bucket(12 + r as Need, vec![]));
                        short(n)
                    })
                });
                Symbol { d: y.d as u8, exits, marks: i.all() & !(i.hit[x] & !i.twice) }
            })
            .collect();
        let mark0 = bucket.len();
        for &m in &i.need {
            bucket.push(Bucket(m, vec![]));
        }
        let mut boundary = vec![Set::ZERO; rel.batch.len()];
        for (w, y) in i.ray.iter().enumerate() {
            bucket[y.d].add(w);
            if y.d % 2 == 0 {
                boundary[w / B].add(w % B);
            }
            if y.d % 2 == 0 || tones[w][0] != tones[w][1] {
                for r in 0..2 {
                    let ix = exit(cell(y.d, 1 - r), tones[w][1 - r], r);
                    if let Some(j) = index[ix] {
                        bucket[j as I].add(w);
                    }
                }
            }
            for m in bits(i.hit[w]) {
                bucket[mark0 + m].add(w);
            }
        }
        Self { sym, bucket, mark0, rel, boundary }
    }

    fn queries(&self, x: I) -> impl Iterator<Item = I> {
        let s = self.sym[x];
        s.exits
            .into_iter()
            .map(|q| q as I)
            .chain((0..12).filter(move |&d| d != s.d as I))
            .chain(bits(s.marks).map(|j| self.mark0 + j))
    }

    #[inline]
    fn witnesses(&self, x: I, q: I) -> impl Iterator<Item = (I, Set)> {
        let inner = self.sym[x].d & 1 != 0;
        let bucket = &self.bucket[q];
        bucket.1.iter().map(move |&(mask, j)| {
            let j = j as I;
            let [a, b, c] = self.rel.batch[j][x]; // x phase vs candidate
            let ok = if q >= self.mark0 {
                // Only here if x doesn't hit, or twice compulsory.
                let mut d = b;
                if x / B == j {
                    d.del(x % B);
                }
                a | c | d
            } else if !inner {
                a | c | b
            } else if q >= 12 {
                // same interior cell needs directed progress.
                (if bucket.0 == 12 { c } else { a }) | ((a | c | b) & self.boundary[j])
            } else if q % 2 == 1 {
                b
            } else {
                a | c | b
            };
            (j, mask & ok)
        })
    }
}

struct Event {
    x: I,
    ac: Option<I>, // None: pay for direct loss
}

/// One watch per obligation of each live symbol. Dangling watches OK
/// on removed symbols.
const NIL: u32 = u32::MAX;
struct Watches {
    head: Vec<u32>,
    pool: Vec<Watch>,
}
struct Watch {
    x: u16,
    q: u16,
    next: u32,
}

struct Fire<'a> {
    p: Problem<'a>,
    live: Vec<Set>,
    events: Vec<Event>,
}

fn first(j: I, m: Set) -> I {
    j * B + m.iter().next().unwrap()
}

impl<'a> Fire<'a> {
    fn run(p: Problem<'a>, raw: &[I]) -> Self {
        let n = p.sym.len();
        let mut live = vec![Set::ONE; p.rel.batch.len()];
        let mut ws = Watches { head: vec![NIL; n], pool: Vec::with_capacity(n * 20) };
        let mut outside = live.clone();
        for &x in raw {
            outside[x / B].del(x % B);
        }

        // Initialize. Prefer parking watches outside proposed losses
        // so that many checks can be skipped. Also collect scores for
        // choosing which losses might be better purchased.
        let mut hard = vec![usize::MAX; n];
        let mut leverage = vec![0u64; n];
        let mut events = Vec::with_capacity(n);
        for x in 0..n {
            for q in p.queries(x) {
                let watch = 'find: {
                    let mut sample = None;
                    let mut weight = 0;
                    for (j, w) in p.witnesses(x, q) {
                        if !(w & outside[j]).any() {
                            if w.any() {
                                weight += w.0.iter().map(|m| m.count_ones() as I).sum::<I>();
                                sample.get_or_insert((j, w));
                            }
                        } else {
                            break 'find Some(first(j, w & outside[j]));
                        }
                    }
                    if let Some((j, m)) = sample {
                        // All witnesses also proposed losses; maybe this
                        // will help ignite x.
                        hard[x] = hard[x].min(weight);
                        let y = first(j, m);
                        leverage[y] += 1024 / weight as u64;
                        Some(y)
                    } else {
                        None
                    }
                };
                let Some(y) = watch else {
                    live[x / B].del(x % B);
                    events.push(Event { x, ac: Some(q) });
                    break;
                };
                if x == y {
                    continue;
                }
                let next = std::mem::replace(&mut ws.head[y], small(ws.pool.len()));
                ws.pool.push(Watch { x: short(x), q: short(q), next });
            }
        }

        // Start with losses hard to derive from others; among these,
        // prefer a narrow zone and high leverage.
        let mut freq = [0; 12];
        for s in &p.sym {
            freq[s.d as I] += 1;
        }
        let mut order = raw.to_vec();
        order.sort_by_cached_key(|&x| {
            (hard[x], std::cmp::Reverse(freq[p.sym[x].d as I]), leverage[x])
        });

        let mut pending = 0;
        loop {
            let y = if pending == events.len() {
                let Some(x) = order.pop() else {
                    break;
                };
                if !live[x / B].get(x % B) {
                    continue;
                }
                live[x / B].del(x % B);
                events.push(Event { x, ac: None });
                x
            } else {
                events[pending].x
            };
            pending += 1;

            let mut next = ws.head[y];
            while next != NIL {
                let at = next;
                let w = &mut ws.pool[at as I];
                next = w.next;
                let x = w.x as I;
                if !live[x / B].get(x % B) {
                    continue;
                }
                let q = w.q as I;
                if let Some(z) = p.witnesses(x, q).find_map(|(j, m)| {
                    let ys = m & live[j];
                    ys.any().then(|| first(j, ys))
                }) {
                    w.next = std::mem::replace(&mut ws.head[z], at);
                } else {
                    live[x / B].del(x % B);
                    events.push(Event { x, ac: Some(q) });
                }
            }
        }
        Self { p, live, events }
    }

    fn live(&self, x: I) -> bool {
        self.live[x / B].get(x % B)
    }
    fn deps<'b>(&'b self, e: &'b Event) -> impl Iterator<Item = I> + 'b {
        e.ac.into_iter().flat_map(|q| self.p.witnesses(e.x, q)).flat_map(|(j, m)| {
            m.0.into_iter()
                .enumerate()
                .flat_map(move |(k, w)| bits(w).map(move |d| j * B + k * 64 + d))
        })
    }

    /// Demand zero zone if exhausted. Otherwise with optional k:
    /// dyad losses for small buckets only.
    fn goals(&self, i: &Input, r: Option<I>, opts: Options) -> (Vec<bool>, bool) {
        let n = self.p.sym.len();
        let mut seen = vec![false; n];
        let mut dead = true;
        for x in 0..n {
            if self.p.sym[x].d == 0 {
                dead &= !self.live(x);
                seen[x] = true;
            }
        }
        if dead {
            return (seen, true);
        }
        let Some(k) = opts.0 else {
            return (vec![true; n], false);
        };
        if let Some(r) = r {
            let key = |x: I| i.p[r][x] * 12 + i.ray[x].d;
            let mut freq = vec![0usize; ty(book().sp[i.k.sp][r].t).p.len() * 12];
            for x in 0..n {
                freq[key(x)] += if self.live(x) { 1_000_000 } else { 1 };
            }
            for x in 0..n {
                seen[x] = freq[key(x)] <= k;
            }
        } else {
            seen.fill(k != 0);
        }
        (seen, false)
    }

    fn burn(self, w: &mut rows::Work, i: &Input, n: I, opts: Options) -> Burns {
        let (mut seen, dead) = self.goals(i, w.half, opts);
        // slice
        for e in self.events.iter().rev() {
            if seen[e.x] {
                for y in self.deps(e) {
                    seen[y] = true;
                }
            }
        }
        // log losses with levels (strictly increasing along AC dependency)
        let input = w.row.clone();
        let mut levels = vec![];
        let mut height = vec![usize::MAX; seen.len()];
        let mut losses = vec![];
        for e in &self.events {
            if seen[e.x] {
                w.row.del(i.ix[e.x]);
                let id = small(w.ids[i.ix[e.x]]);
                if let Some(q) = e.ac {
                    let h = self.deps(e).map(|y| height[y]).max().unwrap_or(0);
                    assert!(h <= levels.len());
                    height[e.x] = 1 + h;
                    if h == levels.len() {
                        levels.push(vec![]);
                    }
                    levels[h].push((id, self.p.bucket[q].0));
                } else {
                    height[e.x] = 0;
                    losses.push(id);
                }
            }
        }
        if dead {
            w.row.clear();
        }
        let record =
            (!losses.is_empty()).then(|| Record { k: i.k.pack(), input, losses: Some(losses) });
        Burns { record, k: i.k, raw: n, levels, dead }
    }
}

pub(super) fn run(
    w: &mut rows::Work,
    i: &Input,
    columns: &Relation,
    no: Vec<I>,
    opts: Option<Options>,
) -> Option<Burns> {
    if no.is_empty() {
        return None;
    }
    let Some(opts) = opts else {
        let input = w.row.clone();
        let losses = no
            .iter()
            .map(|&j| {
                w.row.del(i.ix[j]);
                small(w.ids[i.ix[j]])
            })
            .collect();
        let record = Some(Record { k: w.k.pack(), input, losses: Some(losses) });
        return Some(Burns { record, k: i.k, raw: no.len(), levels: vec![], dead: false });
    };
    Some(Fire::run(Problem::new(i, columns), &no).burn(w, i, no.len(), opts))
}

pub(super) fn apply(
    c: &mut Clock,
    log: &mut EdgeData,
    xs: Vec<Option<Burns>>,
    opts: Option<Options>,
) -> Vec<Option<Record>> {
    if opts.is_none() {
        return xs.into_iter().map(|x| x.and_then(|b| b.record)).collect();
    }
    let h = xs.iter().flatten().map(|b| b.levels.len()).max().unwrap_or(0);
    let s = c.reserve(h + 1);
    let (mut raw, mut kept, mut dead, mut ac) = (0, 0, 0, 0);
    let rs = xs
        .into_iter()
        .map(|x| {
            let b = x?;
            raw += b.raw;
            if let Some(r) = &b.record {
                kept += r.losses.as_ref().unwrap().len();
            }
            let t = &mut log.tape[b.k.sp];
            for (level, l) in b.levels.into_iter().enumerate() {
                ac += l.len();
                t.arc.push((b.k.pack(), small(s + level), l));
            }
            if b.dead {
                dead += 1;
                t.drop.push((b.k.pack(), small(s + h), 0));
            }
            b.record
        })
        .collect();
    println!("ignited {kept}/{raw} dead {dead} extra-ac {ac}");
    rs
}

mod ball;
pub(super) use ball::{Fireball, Step};
