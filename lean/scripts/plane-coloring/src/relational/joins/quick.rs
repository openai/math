//! Lightweight term normalization for *evaluation*. Only affects
//! planner decisions, not checked rewrites.
//!
//! Main target: packing and then unpacking large records. Slice through
//! concatenations, merge adjacent fragments on packing, canonicalize a
//! packed word's association.

use crate::relational_algebra::{DHashMap, Node, Tm};
use std::cell::RefCell;

#[derive(Default)]
struct Norm {
    cache: DHashMap<Tm, Tm>,
    cuts: DHashMap<(Tm, usize, usize), Tm>,
}

thread_local! {
    // Like Tm arena, lives for generator process.
    static N: RefCell<Norm> = RefCell::default();
}

/// Simplify a term, materializing referenced tables as needed. This preserves its value under
/// each assignment.
pub fn norm(t: Tm) -> Tm {
    N.with_borrow_mut(|n| n.norm(t))
}

impl Norm {
    fn norm(&mut self, t: Tm) -> Tm {
        if let Some(&v) = self.cache.get(&t) {
            return v;
        }
        let v = if t.w() == 0 {
            Tm::zero(0)
        } else {
            use Node::*;
            match t.node().map(|x| self.norm(x)) {
                Var(..) | Lit(..) => t,
                App(h, l) => cat(h, l),
                Extract(i, w, x) => self.cut(x, i, w),
                Call(op, x) => op.call(x),
                Mux(c, x, y) => mux(c, x, y),
                Not(x) => not(x),
                op => gate(op),
            }
        };
        self.cache.insert(t, v);
        v
    }

    fn cut(&mut self, x: Tm, i: usize, w: usize) -> Tm {
        if w == 0 || i >= x.w() {
            return Tm::zero(w);
        }
        if w == x.w() && i == 0 {
            return x;
        }
        if let Some(&v) = self.cuts.get(&(x, i, w)) {
            return v;
        }
        let v = if w > x.w() - i {
            let lo = self.cut(x, i, x.w() - i);
            cat(Tm::zero(w - lo.w()), lo)
        } else {
            use Node::*;
            match x.node() {
                Lit(v) => Tm::lit(v.extract(i, w)),
                Extract(j, _, a) => a.extract(i + j, w),
                App(h, l) if i < l.w() && i + w > l.w() => {
                    let m = l.w() - i;
                    cat(self.cut(h, 0, w - m), self.cut(l, i, m))
                }
                App(_, l) if i < l.w() => self.cut(l, i, w),
                App(h, l) => self.cut(h, i - l.w(), w),
                Mux(c, a, b) => mux(c, self.cut(a, i, w), self.cut(b, i, w)),
                Not(a) => not(self.cut(a, i, w)),
                op @ (And(..) | Or(..) | Xor(..)) => gate(op.map(|a| self.cut(a, i, w))),
                _ => x.extract(i, w),
            }
        };
        self.cuts.insert((x, i, w), v);
        v
    }
}

/// Invariant: flattened App pieces nonempty; Extract is proper in-bounds
/// slice of nonliteral atom (not App/Extract/Mux/bitwise).
fn cat(h: Tm, l: Tm) -> Tm {
    fn push(xs: &mut Vec<Tm>, x: Tm) {
        use Node::*;
        if let App(h, l) = x.node() {
            push(xs, l);
            push(xs, h);
        } else {
            if let Some(last) = xs.last_mut() {
                match (last.node(), x.node()) {
                    (Lit(l), Lit(h)) => {
                        *last = Tm::lit(h.app(&l));
                        return;
                    }
                    (Extract(i, u, a), Extract(j, v, b)) if a == b && i + u == j => {
                        *last = if u + v == a.w() { a } else { a.extract(i, u + v) };
                        return;
                    }
                    _ => (),
                }
            }
            xs.push(x);
        }
    }
    if h.w() == 0 {
        return l;
    }
    if l.w() == 0 {
        return h;
    }
    let mut xs = vec![];
    push(&mut xs, l);
    push(&mut xs, h);
    Tm::pack(&xs)
}

fn mux(c: Tm, x: Tm, y: Tm) -> Tm {
    if x == y {
        return x;
    }
    match c.node() {
        Node::Lit(v) => {
            if v.to_bool() {
                x
            } else {
                y
            }
        }
        _ => c.mux(x, y),
    }
}

fn not(x: Tm) -> Tm {
    match x.node() {
        Node::Lit(v) => Tm::lit(v.not()),
        Node::Not(y) => y,
        _ => x.not(),
    }
}

fn gate(op: Node) -> Tm {
    let mut constant = true;
    op.clone().map(|x| {
        if !matches!(x.node(), Node::Lit(_)) {
            constant = false
        }
    });
    if constant {
        // All operands literals.
        return Tm::lit(op.tm().eval(|_| unreachable!()));
    }
    let zero = |x: Tm| matches!(x.node(),Node::Lit(v) if v.is_zero());
    let ones = |x: Tm| matches!(x.node(),Node::Lit(v) if v.not().is_zero());
    use Node::*;
    match op {
        Eq(x, y) if x == y => Tm::bool(true),
        Ult(x, y) if x == y || zero(y) || ones(x) => Tm::bool(false),
        Eq(x, y) if x.w() == 1 && zero(x) => not(y),
        Eq(x, y) if x.w() == 1 && zero(y) => not(x),
        Eq(x, y) if x.w() == 1 && ones(x) => y,
        Eq(x, y) if x.w() == 1 && ones(y) => x,
        And(x, y) if x == y || zero(x) || ones(y) => x,
        And(x, y) if zero(y) || ones(x) => y,
        Or(x, y) if x == y || ones(x) || zero(y) => x,
        Or(x, y) if ones(y) || zero(x) => y,
        Xor(x, y) | Sub(x, y) if x == y => Tm::zero(x.w()),
        Xor(x, y) | Add(x, y) if zero(x) => y,
        Xor(x, y) | Add(x, y) | Sub(x, y) if zero(y) => x,
        Shl(x, y) | Lshr(x, y) if zero(x) || zero(y) => x,
        _ => op.tm(),
    }
}

/// Normalize, deduplicate predicates and compile a first-failure
/// decision list. Labels map Decision indices to original test indices.
/// Inputs must be variables.
pub fn decision(
    vars: &[Tm],
    tests: impl IntoIterator<Item = (Tm, Option<Tm>)>,
) -> (crate::relational_algebra::Decision, Vec<usize>) {
    let mut seen = crate::relational_algebra::DHashSet::default();
    seen.insert(Tm::bool(true));
    let mut keep = vec![];
    let mut labels = vec![];
    for (i, (p, k)) in tests.into_iter().enumerate() {
        let p = norm(p);
        if seen.insert(p) {
            labels.push(i);
            keep.push((p, k.map(norm)));
            if p == Tm::bool(false) {
                break;
            }
        }
    }
    (crate::relational_algebra::Decision::new(vars, &keep), labels)
}

#[test]
fn slice_normalization() {
    let a = Tm::var(80, 0);
    let b = Tm::var(33, 1);
    let c = a.extract(17, 1);
    let pair = a.extract(0, 33).app(b);
    let switch = c.mux(pair, b.app(a.extract(47, 33))).not();

    let mut tests = vec![];
    for i in 0..90 {
        let t = switch
            .extract(0, i / 2)
            .app(a.extract(i, 90 - i / 2))
            .app(pair)
            .extract(i / 2, 80)
            .xor(a);
        tests.push(t.eqb(norm(t)));
    }
    let p = crate::relational_algebra::Program::new(&[a, b], &[Tm::all(&tests)]);
    let n = 128;
    let x = crate::relational_algebra::Column::from_fn(80, n, |k| {
        crate::relational_algebra::Bv::from_fn(80, |i| {
            (!(k as u64)).rotate_left(((k + i) % 64) as u32)
        })
    });
    let y = crate::relational_algebra::Column::from_fn(33, n, |k| {
        crate::relational_algebra::Bv::new(33, k * k + 1)
    });
    assert!(p.eval(n, &[&x, &y])[0].iter().all(|v| v.to_bool()));

    let z = a.extract(42, 38).app(a.extract(10, 32).app(a.extract(0, 10)));
    assert_eq!(norm(z), a);
}
