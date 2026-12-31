//! Internal proof representation and invariants.

pub type Id = u32;
pub type Lit = u32;
pub const NONE: u32 = !0;

pub fn id(n: usize) -> u32 {
    u32::try_from(n).unwrap()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Range {
    pub lo: u32,
    pub hi: u32,
}

impl Range {
    pub const ALL: Self = Self { lo: 0, hi: u32::MAX };

    pub fn empty(self) -> bool {
        self.lo > self.hi
    }

    /// Both should be nonempty.
    pub fn has(self, x: Self) -> bool {
        self.lo <= x.lo && x.hi <= self.hi
    }

    pub fn intersect(self, x: Self) -> Self {
        Self { lo: self.lo.max(x.lo), hi: self.hi.min(x.hi) }
    }
}

/// Pivot is the literal forced true; NONE for conflict.
pub type Step = (Id, Lit);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Input(u32),
    Goal(u32),
    Taut,
    Learned,
}

impl Kind {
    pub fn goal(self) -> bool {
        matches!(self, Kind::Goal(_))
    }
    pub fn input(self) -> bool {
        matches!(self, Kind::Input(_) | Kind::Goal(_))
    }
}

#[derive(Clone, Copy)]
struct Row {
    scope: Range,
    l0: u32,
    l1: u32,
    l2: u32,
    p0: u32,
    p1: u32,
    kind: Kind,
}

pub struct Query {
    pub user: u32,
    pub req: Range,
    pub cap: Box<[Lit]>,
    pub cl: Id,
}

/// Canonical clauses, goal flag and maximal validity interval justified
/// by the stored RUP derivation (or input range). The canonical form of
/// every clause is sorted unique; for inputs the original order (possibly
/// with repetitions) is additionally stored, for export.
///
/// Invariants between optimizer passes: see `Db::check`. Every derived clause
/// has a nonempty proof in forward order ending at the sole conflict step.
/// In replay (falsify all clause literals, propagate these steps), every step
/// produces a new assignment on a fresh variable. All propagations and initial
/// literals are used by some step. Derived clauses are not tautologies.
#[derive(Default)]
pub struct Db {
    rows: Vec<Row>,
    lits: Vec<Lit>,
    steps: Vec<Step>,
    /// External even literal for each internal variable.
    pub ext: Vec<u32>,
    pub queries: Vec<Query>,
}

impl Db {
    pub fn blank(ext: Vec<u32>) -> Self {
        Self { ext, ..Self::default() }
    }
    pub fn n(&self) -> usize {
        self.rows.len()
    }
    pub fn ids(&self) -> std::ops::Range<Id> {
        0..id(self.n())
    }
    pub fn nl(&self) -> usize {
        2 * self.ext.len()
    }
    pub fn external(&self, l: Lit) -> u32 {
        self.ext[(l >> 1) as usize] ^ (l & 1)
    }
    pub fn global(&self, l: Lit) -> bool {
        self.external(l) & 2 == 0
    }
    pub fn scope(&self, i: Id) -> Range {
        self.rows[i as usize].scope
    }
    pub fn kind(&self, i: Id) -> Kind {
        self.rows[i as usize].kind
    }
    pub fn lits(&self, i: Id) -> &[Lit] {
        let r = &self.rows[i as usize];
        &self.lits[r.l0 as usize..r.l1 as usize]
    }
    pub fn width(&self, i: Id) -> u32 {
        let r = &self.rows[i as usize];
        r.l1 - r.l0
    }
    pub fn raw(&self, i: Id) -> &[Lit] {
        let r = &self.rows[i as usize];
        &self.lits[r.l1 as usize..r.l2 as usize]
    }
    pub fn export(&self, i: Id) -> &[Lit] {
        if self.kind(i).input() { self.raw(i) } else { self.lits(i) }
    }
    pub fn proof(&self, i: Id) -> &[Step] {
        let r = &self.rows[i as usize];
        &self.steps[r.p0 as usize..r.p1 as usize]
    }
    pub fn push(&mut self, scope: Range, kind: Kind, c: &[Lit], raw: &[Lit], s: &[Step]) -> Id {
        let i = id(self.n());
        assert_ne!(i, NONE);
        let l0 = id(self.lits.len());
        self.lits.extend_from_slice(c);
        let l1 = id(self.lits.len());
        self.lits.extend_from_slice(raw);
        let l2 = id(self.lits.len());

        let p0 = id(self.steps.len());
        self.steps.extend_from_slice(s);
        let p1 = id(self.steps.len());

        self.rows.push(Row { scope, l0, l1, l2, p0, p1, kind });
        i
    }
    pub fn common(&self, s: &[Step]) -> Range {
        s.iter().fold(Range::ALL, |r, &(j, _)| r.intersect(self.scope(j)))
    }

    /// Discard clauses that do not support any query output.
    pub fn trim(&mut self) {
        let mut new = vec![NONE; self.n()];
        for q in &self.queries {
            new[q.cl as usize] = 0;
        }
        let mut removed = 0;
        for i in self.ids().rev() {
            if new[i as usize] == NONE {
                removed += 1usize;
            } else {
                for &(j, _) in self.proof(i) {
                    new[j as usize] = 0;
                }
            }
        }
        if removed == 0 {
            return;
        }
        let (mut count, mut nl, mut np) = (0u32, 0u32, 0u32);
        for (i, x) in new.iter_mut().enumerate() {
            if *x == NONE {
                continue;
            }
            *x = count;
            let mut r = self.rows[i];
            let dl = r.l0 - nl;
            let dp = r.p0 - np;
            if dl > 0 {
                self.lits.copy_within(r.l0 as usize..r.l2 as usize, nl as usize);
                r.l0 -= dl;
                r.l1 -= dl;
                r.l2 -= dl;
            }
            if dp > 0 {
                self.steps.copy_within(r.p0 as usize..r.p1 as usize, np as usize);
                r.p0 -= dp;
                r.p1 -= dp;
            }
            nl = r.l2;
            np = r.p1;
            self.rows[count as usize] = r;
            count += 1;
        }

        self.rows.truncate(count as usize);
        self.lits.truncate(nl as usize);
        self.steps.truncate(np as usize);
        for (j, _) in &mut self.steps {
            *j = new[*j as usize];
        }
        self.retarget(&new);
    }

    pub fn retarget(&mut self, new: &[Id]) {
        for q in &mut self.queries {
            q.cl = new[q.cl as usize];
            assert_ne!(q.cl, NONE);
        }
    }
}

pub fn normalize(c: &mut Vec<Lit>) {
    c.sort_unstable();
    c.dedup();
}

pub fn tautology(c: &[Lit]) -> Option<Lit> {
    c.windows(2).find_map(|w| (w[0] ^ 1 == w[1]).then_some(w[0]))
}

pub fn subset(a: &[Lit], mut b: &[Lit]) -> bool {
    for &x in a {
        loop {
            let Some((&y, tail)) = b.split_first() else { return false };
            if y > x {
                return false;
            }
            b = tail;
            if x == y {
                break;
            }
        }
    }
    true
}

impl Db {
    pub fn check_queries(&self) {
        for q in &self.queries {
            assert!(!q.req.empty());
            let proved = self.scope(q.cl);
            assert!(
                proved.has(q.req),
                "query id {} requested {:?}, proof supports {:?}",
                q.user,
                q.req,
                proved
            );
            assert!(!self.kind(q.cl).goal());
            assert!(subset(self.lits(q.cl), &q.cap));
        }
    }

    pub fn check(&self) {
        self.check_queries();
        let mut check = Vec::new();
        let mut false_at = vec![NONE; self.nl()];
        let mut used = vec![NONE; self.nl()];

        for i in self.ids() {
            assert!(!self.scope(i).empty());
            let c = self.lits(i);
            assert!(c.windows(2).all(|w| w[0] < w[1]));
            assert!(c.last().is_none_or(|&l| (l as usize) < self.nl()));
            let s = self.proof(i);
            let kind = self.kind(i);
            if kind != Kind::Learned {
                assert!(s.is_empty());
                if kind.input() {
                    check.clear();
                    check.extend_from_slice(self.raw(i));
                    normalize(&mut check);
                    assert_eq!(c, check);
                } else {
                    assert_eq!(self.scope(i), Range::ALL);
                    assert!(c.len() == 2 && c[0] ^ 1 == c[1]);
                }
                continue;
            }

            assert!(tautology(c).is_none());
            assert!(!s.is_empty());
            for &l in c {
                false_at[l as usize] = i;
            }
            let mut here = Range::ALL;
            for (k, &(j, p)) in s.iter().enumerate() {
                assert!(j < i);
                here = here.intersect(self.scope(j));
                assert_eq!(p == NONE, k + 1 == s.len());
                let mut ok = p == NONE;
                for &l in self.lits(j) {
                    if l == p {
                        ok = true;
                    } else {
                        assert_eq!(false_at[l as usize], i);
                        used[l as usize] = i;
                    }
                }
                assert!(ok);
                if self.kind(j).goal() {
                    assert_eq!(p, NONE);
                    assert!(c.iter().all(|&l| self.global(l)));
                }
                if p != NONE {
                    assert_ne!(false_at[p as usize], i);
                    assert_ne!(false_at[(p ^ 1) as usize], i);
                    false_at[(p ^ 1) as usize] = i;
                }
            }
            assert_eq!(self.scope(i), here);
            assert!(c.iter().all(|&l| used[l as usize] == i));
            assert!(s.iter().all(|&(_, p)| p == NONE || used[(p ^ 1) as usize] == i));
        }
    }
}
