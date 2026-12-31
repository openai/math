//! Separation by packing incompatible line pairs.
//!
//! To delete a square, choose a corner pair (p,d,q), in some stabilizer frame.
//! For another gap e we would need some r at both (p,e,_) and (q,e-d,_).
//! The support sets at these two lines are disjoint. To share checks between
//! many exclusions, find a small family of separator cuts. Each deletion uses
//! one cut containing an entire line support and missing the other support.
//! Store bitsets: required/forbidden separator bits per line, realized bits
//! per pipe. The property needed for positive projected pairs is just that the
//! realized bits obey line requirements.

use super::*;

struct Hole {
    corner: I,
    g: G,
    e: I,
    f: I,
}

struct Bin {
    side: [Mask; 2],
}

type Bins = [Vec<Bin>; 4];

struct Choice {
    bin: I,
    flip: I,
    pair: Pair,
    hole: Hole,
}

fn choose(sq: &Square, src: &Source, bins: &Bins) -> Option<Choice> {
    let mut best = None;
    let mut cost = I::MAX;
    sq.each(|corner, c, d| {
        let tab = &src.pair[c.t];
        let [p, q] = c.p;
        if (0..12).all(|e| tab[p][e].meets(&tab[q][(e + 12 - d) % 12])) {
            return;
        }
        let options = &bins[c.t];
        for &g in &ty(c.t).sym {
            let b = Pair::at(sq, corner).turn(g);
            for e in 0..12 {
                let f = (e + 12 - b.d) % 12;
                let left = &tab[b.p][e];
                let right = &tab[b.q][f];
                if left.meets(right) {
                    continue;
                }
                for flip in [0, 1] {
                    let i = options
                        .iter()
                        .position(|bin| {
                            !left.meets(&bin.side[1 - flip]) && !right.meets(&bin.side[flip])
                        })
                        .unwrap_or(options.len());
                    if i < cost {
                        cost = i;
                        best =
                            Some(Choice { bin: i, flip, pair: b, hole: Hole { corner, g, e, f } });
                    }
                }
            }
        }
    });
    best
}

struct Cuts {
    flags: Vec<[I; 2]>, // 0: forbidden, 1: required
    bits: Vec<I>,
}

fn wave(cuts: &mut Cuts, start: I, stop: I, squares: Vec<I>) -> (Vec<I>, Vec<(I, Hole)>) {
    let src = Source::project(squares);
    let mut bins: Bins = from_fn(|_| vec![]);
    let mut live = vec![];
    let mut deleted = vec![];

    for &id in &src.sel {
        let Some(choice) = choose(&book().sq[id], &src, &bins) else {
            live.push(id);
            continue;
        };
        let b = choice.pair;
        let t = b.t;
        if choice.bin == bins[t].len() {
            bins[t].push(Bin { side: Default::default() });
        }
        assert!(start + choice.bin < stop);
        let k = &mut bins[t][choice.bin];
        let mask = 1 << (start + choice.bin);
        for (side, p, e) in
            [(choice.flip, b.p, choice.hole.e), (1 - choice.flip, b.q, choice.hole.f)]
        {
            let line = (t << 14) + (p << 4) + e;
            cuts.flags[line][side] |= mask;
            k.side[side].or(&src.pair[t][p][e]);
        }
        deleted.push((id, choice.hole));
    }

    for t in 0..4 {
        for (i, bin) in bins[t].iter().enumerate() {
            for p in bin.side[1].iter() {
                cuts.bits[(t << 10) + p] |= 1 << (start + i);
            }
        }
    }
    (live, deleted)
}

pub(super) fn run(pack: &Pack, base: &Source, reps: Vec<I>) -> (Vec<I>, I) {
    let mut cuts = Cuts { flags: vec![[0; 2]; 65536], bits: vec![0; 4096] };
    let (one, del0) = wave(&mut cuts, 0, 14, reps);
    let n1 = one.len();
    println!("n1={n1}");
    let (mut live, mut del) = wave(&mut cuts, 14, 18, one);
    assert!(live == base.sel);
    del.extend(del0);

    pack.table("hole", 21, &del, |w, (_, h)| {
        w.put(2, h.corner);
        w.put(11, h.g.0);
        w.put(4, h.e);
        w.put(4, h.f);
    });
    pack.table("flags", 36, &cuts.flags, |w, &[a, b]| {
        w.put(18, a);
        w.put(18, b);
    });
    pack.table("bits", 18, &cuts.bits, |w, &a| w.put(18, a));

    live.extend(del.into_iter().map(|(id, _)| id));
    (live, n1)
}
