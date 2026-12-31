//! Tile matching.
//!
//! Used on the fixed tile list. Denials are recorded by emitting Datalog
//! steps; Lean gets to check the matches it uses against the tile atlas.
//! The speedups here, flag conventions etc are only for finding steps.

use std::collections::{HashMap, HashSet};

use crate::sixfold::*;

type Key = u32;

#[derive(Clone, Copy, Default)]
struct Half {
    word: Raw,
    key: Key,
}

struct Tile {
    pos: Mark,
    neg: Mark,
    ord: bool,
    reg: bool,
    sides: Vec<Half>,
}

struct Atlas {
    rows: Vec<Tile>,
    bans: Vec<Supply>,
}

impl Atlas {
    /// Number keys in the order used by `tile_columns`.
    fn read(text: &str) -> Self {
        let mut bans = vec![Supply::default()];
        let mut keys = HashMap::from([(bans[0], 0)]);
        let rows = text
            .lines()
            .map(|line| {
                let mut ns =
                    line.split_ascii_whitespace().map(|x| u64::from_str_radix(x, 16).unwrap());
                let [pos, neg, o, r] = std::array::from_fn(|_| ns.next().unwrap());
                let mut sides = vec![];
                while let Some(word) = ns.next() {
                    let mask = std::array::from_fn(|_| ns.next().unwrap());
                    let key = *keys.entry(mask).or_insert_with(|| {
                        let k = Key::try_from(bans.len()).unwrap();
                        bans.push(mask);
                        k
                    });
                    sides.push(Half { word: Raw(word), key });
                }
                assert!(matches!(sides.len(), 2 | 4 | 6));
                assert!(o | r == 0 || sides.len() == 2 && o | r == 1);
                Tile { pos, neg, ord: o != 0, reg: r != 0, sides }
            })
            .collect();
        Self { rows, bans }
    }

    fn add_args(&self, args: &mut crate::relational_rules::Args) {
        let n = self.rows.len();
        args.scalars.insert("atlasN".into(), crate::relational_algebra::Tm::nat(32, n));
        let mut table = |name: &str, col| {
            args.tables.insert(name.into(), crate::relational_algebra::Table::input(col));
        };
        table(
            "atlasFlags",
            column(self.rows.iter().map(|t| {
                B::<13>((t.sides.len() / 2) as u64 | (t.ord as u64) << 3 | (t.reg as u64) << 8)
            })),
        );
        table("atlasPos", column(self.rows.iter().map(|t| t.pos)));
        table("atlasNeg", column(self.rows.iter().map(|t| t.neg)));

        let multi = self.rows.iter().rposition(|t| t.sides.len() > 2).map_or(0, |i| i + 1);
        let mut halves = vec![Half::default(); 2 * n + 8 * multi];
        for (i, t) in self.rows.iter().enumerate() {
            for (j, h) in t.sides.iter().enumerate() {
                halves[if j < 2 { 2 * i + j } else { 2 * n + 8 * i + j - 2 }] = *h;
            }
        }
        table("atlasWords", column(halves.iter().map(|h| h.word)));
        table("atlasKeys", column(halves.iter().map(|h| B::<18>(h.key as u64))));
        table("atlasBans", column(self.bans.iter().flat_map(|&m| m.into_iter().chain([0, 0]))));
    }
}

pub struct Tiles {
    atlas: Atlas,
    /// Symmetries sending a word to some tile *first* word.
    charts: HashMap<(Raw, bool), Vec<Sy>>,
    /// Index by full sequence of words.
    index: HashMap<Vec<Raw>, Vec<usize>>,
}

fn source(s: Sy, n: usize, j: usize) -> usize {
    if s.rev() { n - 1 - j } else { j }
}

fn disjoint(u: Supply, v: Supply) -> bool {
    (0..6).all(|j| u[j] & v[j] == 0)
}

impl Tiles {
    pub fn new(text: &str) -> Self {
        let atlas = Atlas::read(text);
        let mut this = Self { atlas, charts: HashMap::new(), index: HashMap::new() };
        let mut seen = HashSet::new();
        for (i, t) in this.atlas.rows.iter().enumerate() {
            this.index.entry(t.sides.iter().map(|h| h.word).collect()).or_default().push(i);
            let w = t.sides[0].word;
            if seen.insert(w) {
                for c in Sy::colors() {
                    for k in 0..12 {
                        let s = c.variant(k % 2 != 0, k / 2);
                        this.charts.entry((s.inv().word(w), s.rev())).or_default().push(s);
                    }
                }
            }
        }
        this
    }

    pub fn add_args(&self, args: &mut crate::relational_rules::Args) {
        self.atlas.add_args(args)
    }

    /// Find any tile matching after symmetry. Exact number of phases.
    fn find(
        &self,
        (pos, neg): (Mark, Mark),
        ord: bool,
        reg: bool,
        sides: &[(Raw, Supply)],
    ) -> Option<(usize, Sy)> {
        let n = sides.len();
        let key = [(sides[0].0, false), (sides[n - 1].0, true)];
        let symmetries = key.iter().filter_map(|k| self.charts.get(k)).flatten();
        let mut words = vec![];
        let mut moved = vec![];
        for &s in symmetries {
            words.clear();
            words.extend((0..n).map(|j| s.word(sides[source(s, n, j)].0)));
            let Some(ids) = self.index.get(&words) else { continue };
            moved.clear();
            let (p, m) = (s.mark(pos), s.mark(neg));
            for &i in ids {
                let t = &self.atlas.rows[i];
                if t.ord && !ord || t.reg && !reg || t.pos & !p != 0 || t.neg & !m != 0 {
                    continue;
                }
                if moved.is_empty() {
                    moved.extend((0..n).map(|j| s.supply(sides[source(s, n, j)].1)));
                }
                if t.sides
                    .iter()
                    .zip(&moved)
                    .all(|(h, &x)| disjoint(x, self.atlas.bans[h.key as usize]))
                {
                    return Some((i, s));
                }
            }
        }
        None
    }

    /// Preview single-phase denials. Doesn't generate a proof.
    pub fn fast(
        &self,
        pos: Mark,
        neg: Mark,
        ord: bool,
        left: Raw,
        x: Supply,
        right: Raw,
        y: Supply,
    ) -> bool {
        self.find((pos, neg), ord, false, &[(left, x), (right, y)]).is_some()
    }

    /// Look for a denial by applying a tile to exactly these phases.
    /// If so derive Never(g,t).
    ///
    /// Requires Single/Double/Triple, singleton hit sets (One),
    /// and Implies(guide context, k).
    pub fn deny(&self, p: &Proof, g: G, t: Tie, k: K) -> bool {
        let guide = p.guide(g);
        let (o, b, k0) = (guide.ord, guide.reg, guide.k);
        let sides: Vec<_> = guide.prev.iter().chain([&t]).flat_map(|&(x, y)| [x, y]).collect();
        let data: Vec<_> = sides.iter().map(|&(hit, cap)| (p.first(hit), p.supply(cap))).collect();
        let Some((i, s)) = self.find(p.context(k), o, b, &data) else { return false };

        let row = B::<32>(i as u64);
        let n = B::<3>((sides.len() / 2) as u64);
        step!(p, tile_site, row, s, k0, k, n, o, b);
        for (j, h) in self.atlas.rows[i].sides.iter().enumerate() {
            let a = source(s, sides.len(), j);
            let cap = sides[a].1;
            step!(p, tile_clear, s, cap, p.upper(cap), B::<18>(h.key as u64));
            step!(p, tile_half, row, s, B::<3>((j / 2) as u64), j % 2 != 0, sides[a], data[a].0);
        }
        match &guide.prev[..] {
            [] => step!(p, tile_single, row, s, g, k0, o, b, t),
            &[x] => step!(p, tile_double, row, s, g, k0, x, t),
            &[x, y] => step!(p, tile_triple, row, s, g, k0, x, y, t),
            _ => panic!(),
        }
        true
    }
}
