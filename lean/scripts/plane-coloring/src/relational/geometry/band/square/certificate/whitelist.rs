//! Whitelists at square snapshots.
//!
//! * Allowed squares (all squares).
//! * Port domains for selected active corners.
//! * Port pairs for selected corner pairs on required arcs: intersect
//!   all corresponding J restrictions.
//!
//! Each claim token addresses one fiber/list. In particular, the allowed
//! squares list can be expensive to certify: it requires every square
//! exclusion up to that point. A caller which can ignore some squares
//! independently is better off using Sq.Any bans.

use super::super::solve::{Opening, Segment, Sheet};
use super::*;
use crate::band_claims::Claim;
use crate::relational_algebra::Node;

#[derive(Clone, Copy)]
enum Kind {
    Any,
    One,
    Next,
    Two,
}
use Kind::*;

const PAIR: usize = RANK_W + SQ + 2 * IX;

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Any => "Sq.wl_any",
            One => "Sq.wl_one",
            Next => "Sq.wl_next",
            Two => "Sq.wl_two",
        }
    }
    fn pred(self) -> &'static str {
        match self {
            Any => ANY,
            One => ONE,
            Next | Two => TWO,
        }
    }
    fn token(self, stamp: Tm, key: Tm) -> Tm {
        let f = Fields(key);
        match self {
            Any => stamp,
            One => Tm::pack(&[stamp, f.sq(), f.i()]),
            Next => Tm::pack(&[stamp, f.sq(), f.i(), f.j(), f.p()]),
            Two => Tm::pack(&[stamp, f.sq(), f.i(), f.j()]),
        }
    }
    fn width(self) -> usize {
        match self {
            Any => RANK_W,
            One => RANK_W + SQ + IX,
            Next => PAIR + PORT,
            Two => PAIR,
        }
    }
    fn record(self, stamp: Tm, key: Tm) -> Tm {
        let f = Fields(key);
        match self {
            Any => stamp.app(key),
            One => self.token(stamp, key).app(f.p()),
            Next | Two => Two.token(stamp, key).app(f.q()).app(f.p()),
        }
    }
    fn cite(self, s: &mut Session, a: Atom, stamp: Tm) -> Whitelist {
        let token = self.token(stamp, a.key());
        let rule = s.cite(a, self.name(), token);
        s.activate(rule);
        Whitelist { rule }
    }
}

#[derive(Clone, Copy)]
pub struct Whitelist {
    pub rule: usize,
}

impl Whitelist {
    /// Suggest joining on this whitelist (after activation).
    pub fn scan(self, s: &mut Session) {
        let effect = s.query().rules[self.rule].effect;
        // Parse Table::has.
        let Node::And(b, _) = effect.node() else { unreachable!() };
        let Node::Ult(index, _) = b.node() else { unreachable!() };
        s.hint(crate::joins::Hint::If(effect));
        s.scan(index);
    }
}

/// Activate snapshot whitelist if selected active corner (Sq.One).
pub fn use_one(s: &mut Session, a: Atom, stamp: Tm) -> Whitelist {
    One.cite(s, a, stamp)
}

pub fn use_next(s: &mut Session, a: Atom, stamp: Tm) -> Whitelist {
    Next.cite(s, a, stamp)
}

// Registration

struct Tokens {
    kind: Kind,
    tokens: Column,
    epochs: Column,
}

fn stamp(o: &Opening) -> Bv {
    Bv::new(RANK_W, o.end)
}

fn port(p: u64) -> Bv {
    Bv::new(PORT, p as I)
}

fn corner(o: &Opening, sheet: &Sheet, i: I) -> Bv {
    Bv::pack(&[stamp(o), Bv::new(SQ, sheet.sq as I), Bv::new(IX, i)])
}

fn sorted(col: Column) -> Table {
    Table::lit(col.select(&col.argsort()))
}

impl Tokens {
    fn new(kind: Kind) -> Self {
        Self { kind, tokens: Column::new(kind.width()), epochs: Column::new(EPOCH) }
    }

    /// Insert token unless undemanded.
    fn add(&mut self, pack: &Pack, o: &Opening, token: &Bv) -> bool {
        if pack.prev().is_some_and(|d| !d.contains(self.kind.name(), token)) {
            return false;
        }
        self.tokens.push(token);
        self.epochs.push(&Bv::new(EPOCH, o.deaths.epoch));
        true
    }

    fn finish(self, pack: &mut Pack, allowed: Table, proof: impl Fn(&mut Session, Tm) + 'static) {
        let ids = self.tokens.argsort();
        let tokens = Table::lit(self.tokens.select(&ids));
        let epochs = Table::lit(self.epochs.select(&ids));
        let k = self.kind;

        let key = pack.schema().key(k.pred());
        let token = Tm::var(k.width(), 1);
        let stamp = token.extract(0, RANK_W);
        let index = tokens.rank(token);
        let guard = match k {
            Any => Tm::bool(true),
            _ => Fields(key).epoch().eqb(epochs.row(index)).and(k.token(stamp, key).eqb(token)),
        };

        pack.add(
            k.name(),
            Claim {
                pred: k.pred().into(),
                priority: 3000 + k as u32,
                ix_w: token.w(),
                rank: stamp,
                valid: tokens.has(token),
                guard,
                effect: allowed.has(k.record(stamp, key)),
            },
            move |s| {
                s.scan(index);
                if tokens.n() > 0 {
                    proof(s, stamp);
                }
            },
        );
    }
}

pub(super) fn register(pack: &mut Pack, history: &History, slots: Slots) {
    // Any
    let mut tokens = Tokens::new(Any);
    let mut allowed = Column::new(Any.width() + SQ);
    for o in &history.opens {
        let t = stamp(o);
        if tokens.add(pack, o, &t) {
            for &u in &o.live {
                allowed.push(&t.app(&Bv::new(SQ, u as I)));
            }
        }
    }
    tokens.finish(pack, sorted(allowed), |s, _| {
        let a = s.root();
        s.invoke(a);
    });

    // One
    let mut tokens = Tokens::new(One);
    let mut allowed = Column::new(One.width() + PORT);
    for o in &history.opens {
        for sheet in &o.selected {
            for i in 0..4 {
                if sheet.dom[i].is_empty() {
                    continue;
                }
                let t = corner(o, sheet, i);
                if tokens.add(pack, o, &t) {
                    for &p in &sheet.dom[i] {
                        allowed.push(&t.app(&port(p)));
                    }
                }
            }
        }
    }
    tokens.finish(pack, sorted(allowed), move |s, _| {
        let a = s.root();
        cover_one(s, a, slots);
    });

    // Next and Two
    let mut pairs = Pairs {
        next: Tokens::new(Next),
        two: Tokens::new(Two),
        allowed: Column::new(PAIR + 2 * PORT),
        play_keys: Column::new(PAIR),
        offsets: vec![],
        plays: Column::new(BAR + 2),
        count: 0,
    };
    for o in &history.opens {
        for sheet in &o.selected {
            pairs.pairs(pack, o, sheet);
        }
    }
    pairs.finish(pack);
}

struct Pairs {
    next: Tokens,
    two: Tokens,
    allowed: Column,
    play_keys: Column,
    offsets: Vec<(usize, usize)>,
    plays: Column,
    count: usize,
}

fn intersection(options: &[(&Segment, usize)]) -> Vec<[u32; 2]> {
    fn pairs((seg, r): (&Segment, usize)) -> Vec<[u32; 2]> {
        seg.js.iter().map(|p| [p[r], p[1 - r]]).collect()
    }
    let mut list = pairs(options[0]);
    for &arc in &options[1..] {
        let mut also = pairs(arc);
        also.sort_unstable();
        list.retain(|p| also.binary_search(p).is_ok());
    }
    list
}

impl Pairs {
    fn pairs(&mut self, pack: &Pack, o: &Opening, sheet: &Sheet) {
        let mut based: [Vec<_>; 16] = Default::default();
        for seg in &sheet.pairs {
            let arc = incidences(sheet.sq as I).iter().find(|a| a.bar[0] == seg.bar as I).unwrap();
            for r in 0..2 {
                based[4 * arc.u[r] + arc.u[1 - r]].push((seg, r));
            }
        }
        for (idx, options) in based.iter().enumerate() {
            if options.is_empty() {
                continue;
            }
            let (i, j) = (idx / 4, idx % 4);
            let t = Bv::new(IX, j).app(&corner(o, sheet, i));
            let both = self.two.add(pack, o, &t);
            let next: Vec<_> =
                sheet.dom[i].iter().map(|&p| self.next.add(pack, o, &port(p).app(&t))).collect();
            if !both && !next.iter().any(|&b| b) {
                continue;
            }

            self.play_keys.push(&t);
            self.offsets.push((self.plays.len(), options.len()));
            self.count = self.count.max(options.len());
            for &(seg, r) in options {
                self.plays.push(&Bv::pack(&[
                    Bv::new(BAR, seg.bar as I),
                    Bv::new(1, r),
                    Bv::bool(seg.gate),
                ]));
            }
            for [x, y] in intersection(options) {
                if both || next[x as I] {
                    let p = port(sheet.dom[i][x as I]);
                    let q = port(sheet.dom[j][y as I]);
                    self.allowed.push(&t.app(&q).app(&p));
                }
            }
        }
    }

    fn finish(self, pack: &mut Pack) {
        let allowed = sorted(self.allowed);
        let plays = Table::lit(self.plays);
        let ids = self.play_keys.argsort();
        let keys = Table::lit(self.play_keys.select(&ids));
        let count = self.count;
        let w = bits(plays.n());
        let starts =
            Table::lit(Column::from_fn(w, ids.len(), |i| Bv::new(w, self.offsets[ids[i]].0)));
        let lengths =
            Table::lit(Column::from_fn(w, ids.len(), |i| Bv::new(w, self.offsets[ids[i]].1)));

        self.next.finish(pack, allowed, move |s, stamp| {
            let a = s.root();
            let endpoints = s.project(a, "Sq.two_one");
            use_one(s, endpoints[1], stamp).scan(s);

            let index = keys.rank(Two.token(stamp, a.key()));
            let start = starts.row(index);
            let len = lengths.row(index);
            for i in 0..count {
                let j = Tm::nat(w, i);
                let at = if i == 0 { start } else { j.ult(len).mux(start.add(j), start) };
                let sym = s.call(a, "Sq.two_bar", plays.row(at)).atoms[0];
                edge_negative(s, sym);
            }
        });
        self.two.finish(pack, allowed, move |s, stamp| {
            // Unconditioned: scan the first port, then apply Next.
            let a = s.root();
            let endpoints = s.project(a, "Sq.two_one");
            use_one(s, endpoints[0], stamp).scan(s);
            use_next(s, a, stamp);
        });
    }
}
