//! Cover certificate generation. Needs blocker queries (`neg::Oracle`),
//! and order matching between the proposed data and the derived relation
//! of candidates. Errors can lead to no proof (or rejection in checking);
//! none of these routines are trusted.

use super::*;

struct Candidate {
    row: usize,
    task: usize,
    rank: usize,
    gap: usize,
    masks: [u32; 4], // ptr*2 + complement bit
}

/// Match the order in the proof relation: Layer, then matching geometry.
fn candidates(c: &Code, used: &[bool]) -> (usize, Vec<Vec<Candidate>>) {
    let mut geo = vec![vec![]; 1 << (GAP + SUBKEY)];
    for g in geom() {
        geo[g.x + (g.selected() << GAP)].push(g);
    }
    let syms = c.syms.data();
    let ranks = c.ranks.data();
    let mut rows: Vec<_> = (0..NPAGES).map(|_| Vec::new()).collect();

    let keys = c.keys.data();
    let ptrs = c.pointers.data();
    let key = |j: usize| keys.word(j, 0) as usize;
    let mut lookup = [0u32; 1 << SUBKEY];
    let mut row = 0;
    let mut j = 0;
    while j < keys.len() {
        let task = key(j) >> SUBKEY;
        let sym = syms.get(task);
        let region = c.calendar.region(task, sym.resize(SP).to_usize());
        let x = adjacency().rays[sym.extract(EDGE, RAY).to_usize()].d;
        let rank = ranks.word(task, 0) as usize;

        let i = j;
        lookup.fill(0);
        while j < keys.len() && key(j) >> SUBKEY == task {
            lookup[key(j) % lookup.len()] = u32::try_from(ptrs.word(j, 0) * 2).unwrap();
            j += 1;
        }
        for k in i..j {
            let s = key(k) % lookup.len();
            for &g in &geo[x + (s << GAP)] {
                let p = page(region, g.y);
                if !used[p] {
                    continue;
                }
                let mut masks = [0; 4];
                if g.kind >= 2 || g.g != 0 {
                    let (z, d) = g.left();
                    masks[LEFT] = lookup[sub(RIGHT, z, d)];
                    let (z, d) = g.right();
                    masks[RIGHT] = lookup[sub(LEFT, z, d)];
                }
                masks[g.kind] = lookup[s] | 1;
                if masks.contains(&2) {
                    continue;
                }

                rows[p].push(Candidate { row, task, rank, gap: g.g, masks });
                row += 1;
            }
        }
    }
    (row, rows)
}

#[derive(Default)]
struct Stats {
    row_edges: usize,
    dense: usize,
    tiles: usize,
    words: [usize; COUNT],
    neg: [usize; COUNT],
    queries: usize,
    exception_labels: usize,
}

struct Legs {
    d: [usize; 2],
    costs: [Vec<u16>; 2],
}
impl Legs {
    fn cost(
        &mut self,
        oracle: &neg::Oracle,
        stats: &mut Stats,
        task: usize,
        side: usize,
        local: usize,
        ray: usize,
    ) -> u8 {
        let k = &mut self.costs[side][local];
        if *k == 256 {
            *k = u16::from(oracle.leg(task, self.d[side], ray));
            stats.queries += 1;
        }
        *k as u8
    }
}

struct Scene {
    words: [usize; COUNT],
    edges: Vec<[usize; COUNT]>,
    rays: Vec<(usize, usize)>,
    dates: Vec<usize>,
}

fn scene(p: usize, layout: &Layout, inputs: &[InputEdge]) -> Scene {
    // For pages whose slot number isn't used, give size 0.
    let region = p >> GAP;
    let ys = p % (1 << GAP);
    if ys >= 12 {
        assert!(inputs.is_empty());
        return Scene { words: [0; COUNT], edges: vec![], rays: vec![], dates: vec![] };
    }

    let mut dates: Vec<_> = inputs.iter().map(|e| e.date).collect();
    dates.sort_unstable();
    dates.dedup();
    let l = page(region, cell(ys, false));
    let r = page(region, cell(ys, true));
    let z = page(region, shift(ys));

    let words = [
        ceil(layout.pages[l].sigs.len()),
        ceil(layout.pages[r].sigs.len()),
        layout.pages[p].words(),
        layout.pages[z].words(),
        ceil(dates.len()),
        0, // exceptions recorded later
    ];

    let mut edges = vec![];
    let mut rays = vec![];
    for e in inputs {
        let sig = |side| {
            let (a, s) = e.sig(side);
            layout.pages[page(region, a)].sigs.binary_search(&s).unwrap()
        };
        edges.push([
            sig(false),
            sig(true),
            layout.pages[p].ray(e.y),
            layout.pages[z].ray(e.z),
            dates.binary_search(&e.date).unwrap(),
            0,
        ]);
        rays.push((e.y, e.z));
    }
    Scene { words, edges, rays, dates }
}

/// Waiver packet, before zero padding exceptions.
type Packet = [Vec<u64>; COUNT];

impl Scene {
    /// Maximal allowances, independently of any negative reasons.
    fn initial(&self, c: &Candidate, bitmaps: &Column) -> Packet {
        let mut w: Packet = array::from_fn(|j| vec![0; self.words[j]]);
        for (m, &a) in w.iter_mut().zip(&c.masks) {
            if a >= 4 {
                for (i, x) in m.iter_mut().enumerate() {
                    let b = bitmaps.word(a as usize / 2 + i, 0);
                    *x = if a % 2 == 0 { b } else { !b };
                }
            } else {
                assert!(a == 0 || a == 3);
            }
        }
        for (i, &t) in self.dates.iter().enumerate() {
            if t >= c.rank {
                break;
            }
            setbit(&mut w[DATE], i);
        }
        w
    }

    /// Finish packet with negative waivers. Prefer cheap leg blockers.
    fn complete(
        &mut self,
        c: &Candidate,
        w: &mut Packet,
        oracle: &neg::Oracle,
        stats: &mut Stats,
        exc: &mut Vec<usize>,
    ) {
        let mut legs = Legs {
            d: [c.gap, shift(c.gap)],
            costs: [EARLY, LATE].map(|j| vec![256; self.words[j] * WORD]),
        };

        for (e, &(y, z)) in self.edges.iter_mut().zip(&self.rays) {
            if [DATE, LEFT, RIGHT, EARLY, LATE].into_iter().any(|j| bitset(&w[j], e[j])) {
                continue;
            }
            let a = legs.cost(oracle, stats, c.task, 0, e[EARLY], y);
            let b = if a == 0 { 255 } else { legs.cost(oracle, stats, c.task, 1, e[LATE], z) };

            let j = if a < 255 && a <= b {
                EARLY
            } else if b < 255 {
                LATE
            } else {
                if e[ADJ] == 0 {
                    e[ADJ] = exc.len();
                    exc.push(y + (z << RAY));
                }
                if oracle.adj(c.task, y, z) == 255 {
                    panic!(
                        "unexplained joint arc: task {}, gap {}, rays {y},{z}, rank {}",
                        c.task, c.gap, c.rank
                    );
                }
                if e[ADJ] / WORD >= w[ADJ].len() {
                    w[ADJ].resize(e[ADJ] / WORD + 1, 0);
                }
                ADJ
            };
            stats.neg[j] += 1;
            setbit(&mut w[j], e[j]);
        }
    }

    /// Delete redundant waivers, before interning packets. This
    /// helps different candidates use the same packet. Start from
    /// an edge cover; for one kind at a time replace its mask by the
    /// labels *needed* (some incident edge not covered otherwise).
    /// Try deleting leg-waiver bits first, since those can contribute
    /// to the cost of negative checks. Keep date masks as prefixes.
    ///
    /// In parallel over a batch (up to 64): for each label a single
    /// word encodes membership for all packets in the batch.
    fn shrink(&self, batch: &mut [Packet], exceptions: usize) {
        let mut sizes = self.words.map(|w| w * WORD);
        sizes[ADJ] = ceil(exceptions) * WORD;
        let mut cols = sizes.map(|n| vec![0u64; n]);

        fn each_set(mut x: u64, mut f: impl FnMut(usize)) {
            while x != 0 {
                f(x.trailing_zeros() as usize);
                x &= x - 1;
            }
        }

        for (i, p) in batch.iter().enumerate() {
            for (mask, col) in p.iter().zip(&mut cols) {
                for (w, &word) in mask.iter().enumerate() {
                    each_set(word, |k| col[w * WORD + k] |= 1 << i);
                }
            }
        }

        let all = u64::MAX >> (WORD - batch.len());
        for j in [EARLY, LATE, LEFT, RIGHT, DATE] {
            cols[j].fill(0);
            let mut need = vec![0u64; sizes[j]];
            for e in &self.edges {
                let cover = cols.iter().zip(e).fold(0, |acc, (col, &label)| acc | col[label]);
                need[e[j]] |= all & !cover;
            }
            if j == DATE {
                let mut suffix = 0;
                for v in need.iter_mut().rev() {
                    suffix |= *v;
                    *v = suffix;
                }
            }

            for p in batch.iter_mut() {
                p[j].fill(0);
            }
            for (k, &word) in need.iter().enumerate() {
                each_set(word, |i| setbit(&mut batch[i][j], k));
            }
            cols[j] = need;
        }
    }

    fn design(
        mut self,
        oracle: &neg::Oracle,
        bitmaps: &Column,
        rows: &[Candidate],
        stats: &mut Stats,
    ) -> Design {
        stats.row_edges += self.edges.len() * rows.len();
        let mut exc = if self.edges.is_empty() { vec![] } else { vec![0] };

        let mut packets = vec![];
        let mut ids = HashMap::new();
        let mut choices = vec![];

        for chunk in rows.chunks(WORD) {
            let mut batch = vec![];
            for c in chunk {
                let mut w = self.initial(c, bitmaps);
                self.complete(c, &mut w, oracle, stats, &mut exc);
                batch.push(w);
            }
            self.shrink(&mut batch, exc.len());
            for w in batch {
                if let Some(&i) = ids.get(&w) {
                    choices.push(i);
                } else {
                    let i = packets.len();
                    choices.push(i);
                    ids.insert(w.clone(), i);
                    packets.push(w);
                }
            }
        }
        drop(ids);
        self.words[ADJ] = ceil(exc.len());
        for packet in &mut packets {
            packet[ADJ].resize(self.words[ADJ], 0);
        }

        for (count, n) in stats.words.iter_mut().zip(self.words) {
            *count += n * rows.len();
        }
        stats.exception_labels += exc.len().saturating_sub(1);
        let packs = ceil(packets.len());
        stats.dense += packs * self.edges.len();
        stats.tiles += packs * self.words.iter().sum::<usize>();

        Design {
            shape: Shape { words: self.words, edges: self.edges, packets },
            exceptions: exc,
            dates: self.dates,
            choices,
        }
    }
}

struct Design {
    shape: Shape<COUNT>,
    dates: Vec<usize>,
    exceptions: Vec<usize>,
    choices: Vec<usize>,
}

pub(super) fn propose(ctx: &Context, b: &Builder, c: &Code) -> Proposal {
    let start = std::time::Instant::now();
    let pages = c.calendar.pages(c.edges, c.dates);
    eprintln!("joint {} edges after split", pages.iter().map(Vec::len).sum::<usize>());
    let layout = Layout::new(&pages);
    let oracle = neg::Oracle::new(ctx, b, c);

    let used: Vec<_> = pages.iter().map(|r| !r.is_empty()).collect();
    let (nr, rows) = candidates(c, &used);
    let mut choices = vec![usize::MAX; nr];
    let mut stats = Stats::default();
    let bitmaps = c.bitmaps.data();
    let mut dates = vec![];
    let mut exceptions = vec![];
    let mut shapes = vec![];
    let mut np = 0;
    for (p, (rows, inputs)) in rows.into_iter().zip(pages).enumerate() {
        let mut d = scene(p, &layout, &inputs).design(&oracle, &bitmaps, &rows, &mut stats);
        for (r, j) in rows.iter().zip(d.choices) {
            choices[r.row] = np + j;
        }
        np += d.shape.packets.len();
        dates.push(d.dates);
        exceptions.push(d.exceptions);
        d.shape.edges.sort_by_key(|e| e[DATE]); // match proof relation
        shapes.push(d.shape);
    }

    eprintln!(
        "joint {nr} rows, {np} packets, {} edge pairs → {} words; {} tiles",
        stats.row_edges, stats.dense, stats.tiles
    );
    eprintln!(
        "  rows×words {:?}, neg {:?}, queries {}, exceptions {}, {:.2}s",
        stats.words,
        stats.neg,
        stats.queries,
        stats.exception_labels,
        start.elapsed().as_secs_f64()
    );

    Proposal {
        cover: Cover::new(shapes),
        packets: table(bits(np), choices),
        used: table(1, used.into_iter().map(|x| x as usize)),
        dates: Segments::new(RANK_W, dates),
        exceptions: Segments::new(RAY * 2, exceptions),
    }
}
