//! Bottom-up simplifier on column syntax. With slicing enabled, pushes
//! extracts through lookups and distributes lookup across append.
//! Heuristics for these instances, not guaranteed to terminate or improve
//! arbitrary programs.

use super::*;
use Op::*;

#[derive(Default)]
struct Simp {
    // None on stack (detect cycles).
    cache: HashMap<Col, Option<Col>>,
    cfg: Config,
}

pub(super) fn run(eq: &mut Equalities, roots: &mut [Col], cfg: &Config) {
    let mut sim = Simp { cfg: cfg.clone(), ..Default::default() };
    for x in roots {
        *x = sim.go(eq, *x);
    }
}

impl Simp {
    /// Return optimized column; also record equivalence.
    fn go(&mut self, eq: &mut Equalities, x: Col) -> Col {
        if let Some(c) = self.cache.get(&x) {
            return c.expect("simplifier cycle");
        }
        self.cache.insert(x, None);

        let out = if x.n() == 0 {
            eq.rule(x, zero(0, x.w()), "nEmpty", args![x.w(), x])
        } else if x.w() == 0 {
            eq.rule(x, zero(x.n(), 0), "wZero", args![x.n(), x])
        } else {
            // Simplify children. Retry via memoized recursion on any
            // change, otherwise use a local rewrite.
            let y = x.op().map(|c| self.go(eq, c)).col();
            if y != x {
                eq.congr(x, y);
                self.go(eq, y)
            } else if let Some(Rule(name, args, y)) = step(x, &self.cfg) {
                eq.rule(x, y, name, args);
                self.go(eq, y)
            } else {
                x
            }
        };
        self.cache.insert(x, Some(out));
        out
    }
}

struct Rule(&'static str, Vec<Arg>, Col);
type Step = Option<Rule>;

macro_rules! hit {
    ($name:ident($($arg:expr),*) : $out:expr) => {
        Some(Rule(stringify!($name), args![$($arg),*], $out))
    }
}

/// Assumes n,w nonzero, children already simplified.
fn step(c: Col, cfg: &Config) -> Step {
    let n = c.n();
    let w = c.w();
    match c.op() {
        Data(_) | Lit(..) | Cat(..) => None,
        Index(..) => {
            if n == 1 {
                hit!(indexOne(w): zero(1,w))
            } else {
                None
            }
        }
        Drop(s, _, x) => {
            if s == 0 && n == x.n() {
                hit!(dropId(n,w,x): x)
            } else {
                None
            }
        }
        Lookup(x, i) => tables::lookup(x, i, cfg.slice),
        Rank(_, x, y) => tables::rank(w, x, y),
        App(x, y) => app(x, y),
        Extract(s, w, x) => extract(x, s, w, cfg),
        Mux(a, x, y) => mux(a, x, y),
        Not(x) => match x.op() {
            Lit(_, k) => {
                let y = Lit(n, k.not()).col();
                hit!(foldNot(n,w,k): y)
            }
            Not(y) => hit!(notNot(n,w,y): y),
            _ => None,
        },
        Shl(x, y) => shift(x, y, true),
        Lshr(x, y) => shift(x, y, false),
        op => binary::step(op),
    }
}

/// Simple slice routing rules (also used by batching).
fn wire(op: &Op, descend: bool) -> Step {
    match *op {
        App(x, y) => {
            let (h, l) = (x.w(), y.w());
            if let (Extract(s, _, a), Extract(t, _, b)) = (x.op(), y.op())
                && a == b
                && s == t + l
            {
                return hit!(fuse(x.n(),a.w(),t,h,l,a): a.slice(t,h+l));
            }
        }
        Extract(s, k, x) => {
            let n = x.n();
            let w = x.w();
            if s == 0 && k == w {
                return hit!(extractId(n,w,x): x);
            }
            if s <= w && k <= w - s {
                match x.op() {
                    Extract(t, _, a) => {
                        return hit!(extractExtract(n,a.w(),t,w,s,k,a,OK): a.slice(t+s,k));
                    }
                    App(a, b) if descend => {
                        let (h, l) = (a.w(), b.w());
                        if s >= l {
                            return hit!(extractLeft(n,h,l,s,k,a,b,OK): a.slice(s-l,k));
                        } else if s + k <= l {
                            return hit!(extractRight(n,h,l,s,k,a,b,OK): b.slice(s,k));
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
    None
}

/// Reassociate extracts; if descend, also route unambiguous slices
/// through app. Or fuse two extracts under app. Single step.
pub(super) fn wire_step(eq: &mut Equalities, c: Col, descend: bool) -> Option<Col> {
    let Rule(name, args, y) = wire(&c.op(), descend)?;
    Some(eq.rule(c, y, name, args))
}

fn app(x: Col, y: Col) -> Step {
    let n = x.n();
    let (h, l) = (x.w(), y.w());
    if h == 0 {
        return hit!(appRight(n,l,x,y): y);
    }
    if l == 0 {
        return hit!(appLeft(n,h,x,y): x);
    }
    if let Some(r) = wire(&App(x, y), false) {
        return Some(r);
    }
    match (x.op(), y.op()) {
        (Lit(_, a), Lit(_, b)) => {
            let z = Lit(n, a.app(&b)).col();
            hit!(foldApp(n,h,l,a,b): z)
        }
        (Lit(_, z), Index(..)) if z.is_zero() && crate::relational_algebra::bits(n - 1) <= l => {
            hit!(widenIndex(n,h,l,OK): Index(n,h+l).col())
        }
        (Lit(..), App(a, b)) if a.litval().is_some() => {
            hit!(groupLeft(n,h,a.w(),b.w(),x,a,b): x.app(a).app(b))
        }
        (App(a, b), Lit(..)) if b.litval().is_some() => {
            hit!(groupRight(n,a.w(),b.w(),l,a,b,y): a.app(b.app(y)))
        }
        _ => None,
    }
}

fn extract(x: Col, s: usize, k: usize, cfg: &Config) -> Step {
    let n = x.n();
    let w = x.w();
    if s >= w {
        return hit!(extractHigh(n,w,s,k,x,OK): zero(n,k));
    }
    if let Some(r) = wire(&Extract(s, k, x), true) {
        return Some(r);
    }
    if let Some(a) = x.litval() {
        let y = Lit(n, a.extract(s, k)).col();
        return hit!(foldExtract(n,w,s,k,a): y);
    }
    // split at app boundary or for zero extension
    let split = |p: usize| {
        let (h, l) = (s + k - p, p - s);
        hit!(split(n,w,s,h,l,x): x.slice(p,h).app(x.slice(s,l)))
    };
    if s + k > w {
        return split(w);
    }

    let cut = |v: Col| v.slice(s, k);
    match x.op() {
        Index(..) if s == 0 => hit!(indexLow(n,w,k,OK): Index(n,k).col()),
        App(_, b) => split(b.w()),
        Mux(c, a, b) => hit!(extractMux(n,w,s,k,c,a,b): Mux(c,cut(a),cut(b)).col()),
        Not(a) => hit!(extractNot(n,w,s,k,a,OK): Not(cut(a)).col()),
        And(a, b) if cfg.slice_logic => hit!(extractAnd(n,w,s,k,a,b): And(cut(a),cut(b)).col()),
        Or(a, b) if cfg.slice_logic => hit!(extractOr(n,w,s,k,a,b): Or(cut(a),cut(b)).col()),
        Xor(a, b) if cfg.slice_logic => hit!(extractXor(n,w,s,k,a,b): Xor(cut(a),cut(b)).col()),
        Cat(a, b) if cfg.slice => hit!(extractCat(n,w,a.n(),s,k,a,b): Cat(cut(a),cut(b)).col()),
        Drop(r, _, a) if cfg.slice => hit!(extractDrop(n,w,r,s,k,a): Drop(r,n,cut(a)).col()),
        Lookup(a, b) if cfg.slice && !rank_lookup(a, b) => {
            hit!(extractLookup(n,w,b.w(),a.n(),s,k,a,b): cut(a).lookup(b))
        }
        _ => None,
    }
}

fn mux(c: Col, x: Col, y: Col) -> Step {
    let n = c.n();
    let w = x.w();
    if x == y {
        return hit!(muxSelf(n,w,c,x): x);
    }
    if let Some(k) = c.litval() {
        if k.to_bool() { hit!(muxOne(n,w,x,y): x) } else { hit!(muxZero(n,w,x,y): y) }
    } else if let Not(d) = c.op() {
        hit!(muxNot(n,w,d,x,y): Mux(d,y,x).col())
    } else if w != 1 {
        None
    } else if let Some(k) = x.litval() {
        if k.to_bool() {
            hit!(mux1X(n,c,y): Or(c,y).col())
        } else {
            hit!(mux0X(n,c,y): And(Not(c).col(),y).col())
        }
    } else if let Some(k) = y.litval() {
        if k.to_bool() {
            hit!(muxX1(n,c,x): Or(Not(c).col(),x).col())
        } else {
            hit!(muxX0(n,c,x): And(c,x).col())
        }
    } else {
        None
    }
}

fn is_zero(x: Col) -> bool {
    x.litval().is_some_and(|a| a.is_zero())
}
fn shl_small(x: Col, s: usize) -> Col {
    x.slice(0, x.w() - s).app(zero(x.n(), s))
}

fn shift(x: Col, y: Col, left: bool) -> Step {
    let (n, w, k) = (x.n(), x.w(), y.w());
    if is_zero(x) {
        if left { hit!(zeroShl(n,w,k,y): x) } else { hit!(zeroLshr(n,w,k,y): x) }
    } else {
        let a = y.litval()?;
        let s = a.as_usize().unwrap_or(usize::MAX);
        if s >= w {
            if left {
                hit!(shlLarge(n,w,k,a,x,OK,OK): zero(n,w))
            } else {
                hit!(lshrLarge(n,w,k,a,x,OK,OK): zero(n,w))
            }
        } else if left {
            hit!(shlLit(n,w,k,s,x,OK,OK): shl_small(x,s))
        } else {
            hit!(lshrLit(n,w,k,s,x,OK): x.slice(s,w))
        }
    }
}

mod binary;
mod tables;
