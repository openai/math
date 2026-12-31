//! Formula instantiation. Variables are symbol applications. A newly used
//! gate variable triggers its defining instance. No correctness is trusted:
//! we keep metadata on instances to build a later proof certificate.

use crate::finite_model::{
    num::Num,
    schema::{ALL, App, Eval, Interval, Schema},
};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

/// Solver literals: signed 1-based.
pub type Lit = i32;
pub const ONE: Lit = 1;

pub struct Var {
    pub app: App,
    pub global: bool,
}

/// Provenance of input clause / goal.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Reason {
    pub rule: App,
    pub range: Interval,
}

#[derive(Clone, Copy, Default, Eq, PartialEq)]
pub struct Mark {
    pub vars: usize,
    pub clauses: usize,
    pub words: usize, // CNF (incl zero separators)
    pub goals: usize,
}

/// A frame in the append-only log.
#[derive(Default)]
pub struct Block {
    pub start: Mark,
    pub vars: Vec<Var>,
    ids: HashMap<App, Lit>,
    pub cnf: Vec<Lit>,
    pub goals: Vec<[Lit; 2]>, // antecedent (positive convention), consequent
    clauses: Vec<Option<Reason>>,
    goal_reasons: Vec<Reason>,
}

impl Block {
    fn with(start: Mark) -> Self {
        Self { start, ..Self::default() }
    }
}

/// Clone operation: share immutable parent frames, each with local variable
/// hash table. Optimize a shallow chain of clones.
pub struct Formula {
    older: Vec<Rc<Block>>,
    cur: Block,
    pub lot: u32,
    pub active: Interval,
    pub mark: Mark,
    pub raw: bool,
}

impl Formula {
    pub fn new(s: &Schema, ev: &mut Eval, lot: u32) -> Self {
        let mut f = Formula {
            older: vec![],
            cur: Block::default(),
            lot,
            active: ALL,
            mark: Mark::default(),
            raw: false,
        };
        // Always include the true-literal rule. In monadic mode
        // also a trivial goal, for nonemptiness in solver search.
        assert_eq!(f.var(s, ev, App::new(0, Num::ZERO)), ONE);
        let init = |i| Reason { rule: App::new(i, Num::ZERO), range: ALL };
        f.clause(&[ONE], Some(init(0)));
        if lot >= 0x80000000 {
            f.goal(ONE, ONE, init(1));
        }
        f
    }

    pub fn branch(&mut self) -> Self {
        let mark = self.mark;
        if self.cur.start != mark {
            self.older.push(Rc::new(std::mem::replace(&mut self.cur, Block::with(mark))));
        }
        Formula {
            older: self.older.clone(),
            cur: Block::with(mark),
            lot: self.lot,
            active: self.active,
            mark,
            raw: self.raw,
        }
    }

    pub fn blocks(&self) -> impl DoubleEndedIterator<Item = &Block> {
        self.older.iter().map(|b| b.as_ref()).chain(std::iter::once(&self.cur))
    }

    fn find(&self, i: usize, offset: fn(Mark) -> usize) -> (&Block, usize) {
        self.blocks().rev().find_map(|b| Some((b, i.checked_sub(offset(b.start))?))).unwrap()
    }
    pub fn info(&self, l: Lit) -> &Var {
        let (b, i) = self.find(l.unsigned_abs() as usize - 1, |m| m.vars);
        &b.vars[i]
    }
    pub fn reason(&self, i: usize) -> &Reason {
        let (b, i) = self.find(i, |m| m.clauses);
        b.clauses[i].as_ref().unwrap()
    }
    pub fn goal_reason(&self, i: usize) -> &Reason {
        let (b, i) = self.find(i, |m| m.goals);
        &b.goal_reasons[i]
    }

    fn var(&mut self, s: &Schema, ev: &mut Eval, a: App) -> Lit {
        for b in self.blocks().rev() {
            if let Some(&l) = b.ids.get(&a) {
                return l;
            }
        }
        self.mark.vars += 1;
        let l = Lit::try_from(self.mark.vars).unwrap();
        let global = ev.rigid(s, self.lot, &a);
        self.cur.vars.push(Var { app: a.clone(), global });
        self.cur.ids.insert(a.clone(), l);

        // On-demand Tseitin expansion.
        if let Some(i) = s.syms[a.id as usize].def {
            self.instantiate(s, ev, i, &a.arg, ALL);
        }
        l
    }

    fn lit(&mut self, s: &Schema, ev: &mut Eval, (a, neg): (App, bool)) -> Lit {
        let l = self.var(s, ev, a);
        if neg { -l } else { l }
    }

    fn narrow(&mut self, why: &Reason) {
        self.active = self.active.cap(why.range);
        assert!(
            !self.active.empty(),
            "incompatible rules (empty ix intersection); check ix filter"
        );
    }

    fn clause(&mut self, lits: &[Lit], why: Option<Reason>) {
        if let Some(w) = &why {
            self.narrow(w);
        } else {
            self.raw = true;
        }
        self.cur.clauses.push(why);
        self.cur.cnf.extend_from_slice(lits);
        self.cur.cnf.push(0);
        self.mark.clauses += 1;
        self.mark.words += lits.len() + 1;
    }

    fn goal(&mut self, a: Lit, b: Lit, why: Reason) {
        assert!(self.info(a).global, "non-global goal antecedent, instance {why:?}");
        self.narrow(&why);
        self.cur.goals.push([a, b]);
        self.cur.goal_reasons.push(why);
        self.mark.goals += 1;
    }

    fn instantiate(&mut self, s: &Schema, ev: &mut Eval, i: usize, arg: &Num, range: Interval) {
        let rule = &s.rules[i];
        let why = Reason { rule: App::new(i, arg.clone()), range };

        ev.set(self.lot, arg);
        let head = rule.head.as_ref().map(|l| ev.lit(s, l));
        let mut args = vec![];
        ev.body(s, &rule.body, &mut args);

        if rule.want {
            assert_eq!(args.len(), 2);
            let mut it = args.into_iter();
            let a = -self.lit(s, ev, it.next().unwrap());
            let b = self.lit(s, ev, it.next().unwrap());
            self.goal(a, b, why);
            return;
        }

        let head = head.map(|l| self.lit(s, ev, l));

        // A pure-true leaf suffices: skip the rest of the definition.
        if args.iter().any(|(a, n)| a.id == 0 && !n) {
            if let Some(h) = head {
                self.clause(&[h, -ONE], Some(why));
            }
            return;
        }

        let mut clause: Vec<_> = args.into_iter().map(|l| self.lit(s, ev, l)).collect();
        let mut taut = dedup(&mut clause);

        if let Some(h) = head {
            // h iff disjunction: one reverse clause per disjunct.
            for &l in &clause {
                if l != h {
                    if -l == h {
                        self.clause(&[h], Some(why.clone()));
                    } else {
                        self.clause(&[h, -l], Some(why.clone()));
                    }
                } else {
                    taut = true;
                }
            }
            // Negated head first in forward clause.
            clause.retain(|l| *l != -h);
            clause.insert(0, -h);
        }
        if !taut {
            self.clause(&clause, Some(why));
        }
    }

    pub fn assumptions(&mut self, s: &Schema, ev: &mut Eval, row: u32) -> Option<Vec<Lit>> {
        let (lot, ix) = ev.query_key(s, row)?;
        if self.lot != lot || !self.active.contains(ix) {
            return None;
        }
        let mut args = vec![];
        ev.set(lot, &row.into());
        ev.body(s, &s.query.as_ref().unwrap().body, &mut args);
        if args.iter().any(|(a, n)| a.id == 0 && !n) {
            return Some(vec![-ONE]);
        }
        let mut v: Vec<_> = args.into_iter().map(|l| -self.lit(s, ev, l)).collect();
        dedup(&mut v);
        Some(v)
    }
}

/// Deduplicate in place. Returns whether complementary pair present.
fn dedup(v: &mut Vec<Lit>) -> bool {
    let mut taut = false;
    if v.len() <= 16 {
        let mut j = 0;
        for i in 0..v.len() {
            let l = v[i];
            if !v[..j].contains(&l) {
                taut |= v[..j].contains(&(-l));
                v[j] = l;
                j += 1;
            }
        }
        v.truncate(j);
    } else {
        let mut seen = HashSet::with_capacity(v.len());
        v.retain(|&l| {
            taut |= seen.contains(&(-l));
            seen.insert(l)
        });
    }
    taut
}

/// Domain for a group of adjacent parameters.
pub struct Domain {
    pub width: usize,
    pub set: Set,
}
pub enum Set {
    List(Vec<Num>),
    Range(Num, Num), // Half-open.
}

impl Domain {
    fn empty(&self) -> bool {
        match &self.set {
            Set::List(v) => v.is_empty(),
            Set::Range(a, b) => a >= b,
        }
    }

    fn extend(&self, offset: usize, arg: &Num, mut f: impl FnMut(usize, Num)) {
        let stop = offset + self.width;
        let mut call = |x: &Num| f(stop, x.append(arg, offset, stop));
        match &self.set {
            Set::List(v) => {
                for x in v {
                    call(x);
                }
            }
            Set::Range(lo, hi) => {
                let mut x = lo.clone();
                while &x < hi {
                    call(&x);
                    x = x.succ();
                }
            }
        }
    }
}

struct Adder<'a> {
    s: &'a Schema,
    f: &'a mut Formula,
    ev: &'a mut Eval,
    rule: usize,
    ix: Option<u32>,
    range_need: usize,
}

impl Adder<'_> {
    fn go(
        &mut self,
        ds: &[Domain],
        offset: usize,
        arg: Num,
        mut cut: usize,
        mut range: Option<Interval>,
    ) {
        let s = self.s;
        let rule = &s.rules[self.rule];
        let available = if ds.is_empty() { usize::MAX } else { offset };
        self.ev.set(self.f.lot, &arg);
        while let Some(&g) = rule.guard.get(cut) {
            if s.need(g) > available {
                break;
            }
            if !self.ev.get(s, g).bool() {
                return;
            }
            cut += 1;
        }
        if range.is_none() && self.range_need <= available {
            let r = self.ev.range(s, rule);
            if r.empty() || self.ix.is_some_and(|i| !r.contains(i)) {
                return;
            }
            range = Some(r);
        }
        if let Some((d, rest)) = ds.split_first() {
            d.extend(offset, &arg, |k, v| self.go(rest, k, v, cut, range));
        } else {
            self.f.instantiate(s, self.ev, self.rule, &arg, range.unwrap());
        }
    }
}

fn product(ds: &[Domain], offset: usize, arg: Num, f: &mut impl FnMut(Num)) {
    if let Some((d, rest)) = ds.split_first() {
        d.extend(offset, &arg, |k, v| product(rest, k, v, f));
    } else {
        f(arg);
    }
}

impl Formula {
    pub fn add(&mut self, s: &Schema, ev: &mut Eval, rule: usize, ds: &[Domain], ix: Option<u32>) {
        if !ds.iter().any(Domain::empty) {
            let range_need =
                s.rules[rule].range.map(|(l, h)| s.need(l).max(s.need(h))).unwrap_or(0);
            Adder { s, f: self, ev, rule, ix, range_need }.go(ds, 0, Num::ZERO, 0, None);
        }
    }

    pub fn vars(&mut self, s: &Schema, ev: &mut Eval, sym: usize, ds: &[Domain]) -> Vec<Lit> {
        let mut v = vec![];
        if !ds.iter().any(Domain::empty) {
            product(ds, 0, Num::ZERO, &mut |arg| {
                v.push(self.var(s, ev, App::new(sym, arg)));
            });
        }
        v
    }
}
