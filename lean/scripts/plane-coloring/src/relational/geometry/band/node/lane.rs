//! Choosing questions for binary splits.
//!
//! Choose questions by estimating how many assignments a split would exclude. The order breaks
//! ties deterministically. Each exclusion is justified by a charge certificate on complementary
//! icons.

use super::*;

pub(super) fn diff(mut x: Mask, y: &Mask) -> Mask {
    for (a, b) in x.0.iter_mut().zip(y.0.iter()) {
        *a &= !*b;
    }
    x
}

pub(super) fn subset(x: &Mask, y: &Mask) -> bool {
    x.0.iter().zip(y.0.iter()).all(|(a, b)| a & !b == 0)
}

pub(super) fn size(x: &Mask) -> u32 {
    x.0.iter().map(|w| w.count_ones()).sum()
}

pub(super) struct Query {
    pub lane: Option<I>,
    pub base: bool,
    pub twice: bool,
    pub mask: Mask,
}

pub(super) struct Lane {
    pub all: Mask,
    cap: I,
    tests: Vec<(Mask, u64)>,
}

pub(super) fn lanes(t: I) -> &'static [Lane] {
    static CELL: OnceLock<[Vec<Lane>; 2]> = OnceLock::new();
    if t >= T { &[] } else { &CELL.get_or_init(|| from_fn(build))[t] }
}

fn build(t: I) -> Vec<Lane> {
    let m = icons(t);
    let ps = &ty(t).p;
    let labels: Vec<_> = ps.iter().map(|a| emblem(t, *a)).collect();
    (0..m + [2, 5][t])
        .map(|i| {
            let mut all = Mask::default();
            let mut atoms = BTreeMap::new();
            let mut sets = [Mask::default(); 18];
            for (p, k) in labels.iter().enumerate() {
                if let Some(&(_, (x, y, z))) = k.iter().find(|e| e.0 == i) {
                    all.add(p);
                    let code = z | (x << 6) | (y << 12);
                    for j in bits(code as u64) {
                        sets[j].add(p);
                    }
                    atoms.entry(code).or_insert_with(Mask::default).add(p);
                }
            }
            let mut tests: Vec<_> = sets
                .into_iter()
                .enumerate()
                .map(|(j, s)| {
                    let primary = if i < m { j / 6 == 1 } else { j < 6 };
                    (s, if primary { 115 } else { 103 })
                })
                .collect();
            tests.extend(atoms.into_values().map(|s| (s, 93)));
            let cap = if i >= m && t == P { 1 } else { 2 };
            Lane { all, cap, tests }
        })
        .collect()
}

/// Ancestor IDs, last to first, including roots.
pub(super) fn path(e: &[Entry], i: I) -> impl Iterator<Item = I> + '_ {
    std::iter::successors(Some(i), move |&j| e[j].parent)
}

pub(super) fn base_yes(v: &VVert, e: &[Entry]) -> [Option<I>; 10] {
    let mut yes = [None; 10];
    if v.t < T {
        for i in path(e, v.ctx) {
            if e[i].base && e[i].yes {
                yes[e[i].lane.unwrap()] = Some(i);
            }
        }
    }
    yes
}

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Crown,
    Root,
    Bell,
}

impl VVert {
    /// Resolve a particular member of the initial icon queries.
    /// Skips questions with no yes possibility remaining.
    fn root(&mut self, e: &[Entry]) -> Option<Query> {
        let dom = self.dom();
        while self.prefix < icons(self.t) {
            let i = self.prefix;
            self.prefix += 1;
            // In P only ask the second member of each pair
            // if we already got a yes for its partner.
            if self.t == P && i % 2 != 0 && base_yes(self, e)[i - 1].is_none() {
                continue;
            }
            let mask = lanes(self.t)[i].all;
            if mask.meets(&dom) {
                return Some(Query { lane: Some(i), base: true, twice: false, mask });
            }
        }
        None
    }

    /// The T/S contexts record sorted lists of occurred pipes with
    /// nonempty expenditure. One positive mark per list entry.
    fn tip(&self, e: &[Entry]) -> Option<Query> {
        let mut seen = Mask::default();
        for i in path(e, self.ctx) {
            seen.or(&e[i].mask);
        }
        let p = self.a.ps.iter().copied().find(|&p| pipe(self.t, p).spent != 0 && !seen.get(p))?;
        Some(Query { lane: None, base: false, twice: false, mask: [p].into_iter().collect() })
    }

    pub(super) fn kind(&self) -> Kind {
        if self.t >= T {
            Kind::Bell
        } else if self.prefix < icons(self.t) {
            Kind::Root
        } else {
            Kind::Crown
        }
    }

    pub(super) fn ask(&mut self, e: &[Entry], k: Kind) -> Option<Query> {
        match k {
            Kind::Root => self.root(e),
            Kind::Bell => self.tip(e),
            Kind::Crown => self.score(e),
        }
    }

    /// Optionally rerank a shortlist by probing both children.
    pub(super) fn choose(
        &mut self,
        e: &[Entry],
        k: Kind,
        cat: &Catalog,
        top: I,
        rate: &(impl Fn(I, &VVert) -> u64 + Sync),
    ) -> Option<Query> {
        if top <= 1 || !matches!(k, Kind::Crown) || self.t != D || self.sym.len() != 1 {
            return self.ask(e, k);
        }
        let mut opts = self.options(e);
        if opts.len() <= 1 {
            return opts.pop().map(|x| x.1);
        }
        opts.truncate(top);

        // Rebase ancestry for scoring probes only.
        let mut hist = path(e, self.ctx).map(|i| e[i].clone()).collect::<Vec<_>>();
        hist.reverse();
        for i in 1..hist.len() {
            hist[i].parent = Some(i - 1);
        }
        let m = hist.len();
        let mut here = self.clone();
        here.tunes.clear();
        here.ctx = m;
        let mut best = 0u128;
        let mut pick = None;
        let den = opts[0].0;
        for (pri, q) in opts {
            let [x, y] = [false, true].map(|yes| {
                let mut v = here.clone();
                hist.push(Entry {
                    parent: Some(m - 1),
                    yes,
                    twice: q.twice,
                    mask: q.mask,
                    lane: q.lane,
                    base: q.base,
                    ..hist[m - 1].clone()
                });
                let mut log = Local::new(Clock::default(), m);
                v.entered(&hist, cat, &mut log);
                if v.live {
                    v.press(&hist, cat, &mut log, true);
                }
                hist.pop();
                // rate gives probe cost (0 dead); maximize reward.
                let n = self.a.ps.len() as u64 * 64;
                let cost = if v.live { rate(self.ctx, &v) } else { 0 };
                let reward = if cost == 0 { n * 3 } else { n - n.min(cost) };
                (reward + n / 4) as u128
            });
            let score = x * y * (pri as u128 + den as u128);
            if score > best {
                best = score;
                pick = Some(q);
            }
        }
        pick
    }

    fn score(&self, e: &[Entry]) -> Option<Query> {
        self.options(e).into_iter().next().map(|x| x.1)
    }

    fn options(&self, e: &[Entry]) -> Vec<(u64, Query)> {
        let yes = base_yes(self, e);
        let dom = self.dom();
        let ci = icons(self.t);
        let mut compat = vec![Mask::default(); ty(self.t).p.len()];
        self.a.each(|p, q, g| {
            if g & !1 != 0 {
                compat[p].add(q)
            }
        });
        let adj = |s: &Mask| {
            let mut r = *s;
            for p in s.iter() {
                r.or(&compat[p]);
            }
            r
        };
        let mut opts = vec![];
        for (i, l) in lanes(self.t).iter().enumerate() {
            if i < ci && (yes[i].is_none() || yes[i ^ 1].is_none()) {
                continue;
            }
            let all = dom.and(&l.all);
            if !all.any() {
                continue;
            }
            let mut req: Vec<Mask> = vec![];
            let mut counted = l.cap == 1;
            for j in path(e, self.ctx) {
                let q = &e[j];
                if q.lane == Some(i) {
                    counted |= q.twice;
                    if q.yes {
                        let s = dom.and(&q.mask);
                        if !req.iter().any(|x| subset(x, &s)) {
                            req.push(s);
                        }
                    }
                }
            }

            let mut offer = |twice, mask, a: Mask, b: Mask, quality: u64| {
                let n = self.a.ps.len() as u64;
                let gain = |s: Mask| 25 * (n - size(&s) as u64) + n;
                let q = quality * if i < ci { 2 } else { 1 };
                let score = gain(a) * gain(b) * q * q;
                opts.push((score, Query { lane: Some(i), base: false, twice, mask }));
            };

            // Pipes which have a possible second lane occurrence.
            let two: Mask = all.iter().filter(|&p| compat[p].meets(&all)).collect();

            if !counted && !req.is_empty() && two.any() {
                let mut one = all;
                for r in &req {
                    one.cut(r);
                }
                let no = diff(adj(&one), &diff(all, &one));
                offer(true, l.all, adj(&two), no, 115);
            }

            let mut seen = Bag::new();
            for &(q, quality) in &l.tests {
                for mask in [q, diff(l.all, &q)] {
                    let s = all.and(&mask);
                    if !s.any() || !seen.insert(s) || req.iter().any(|r| subset(r, &s)) {
                        continue;
                    }
                    let mut a = adj(&s);
                    for r in &req {
                        // If at most two occurrences, a pipe outside s
                        // must itself satisfy all requests disjoint from s.
                        if !s.meets(r) {
                            a.cut(&adj(&two.and(&s)));
                            a = diff(a, &diff(diff(all, &s), r));
                        }
                    }
                    let mut b = diff(dom, &s);
                    if self.sym.len() > 1 {
                        for &g in &self.sym {
                            for p in s.iter() {
                                b.del(g.p(self.t, p));
                            }
                        }
                    }
                    for r in &req {
                        b.cut(&adj(&diff(*r, &s)));
                    }
                    offer(false, mask, a, b, quality);
                }
            }
        }
        opts.sort_by_key(|x| std::cmp::Reverse(x.0));
        opts
    }
}
