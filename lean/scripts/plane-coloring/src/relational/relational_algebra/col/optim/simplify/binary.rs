//! Simplification of binary operations on equal-width operands.

use super::*;

pub(super) fn step(op: Op) -> Step {
    let (x, y) = match op {
        And(x, y)
        | Or(x, y)
        | Xor(x, y)
        | Add(x, y)
        | Sub(x, y)
        | Eq(x, y)
        | Ult(x, y)
        | Mul(x, y)
        | Udiv(x, y)
        | Umod(x, y) => (x, y),
        _ => unreachable!(),
    };
    let (a, b) = (x.litval(), y.litval());
    special(&op, x, y)
        .or_else(|| bit(&op, x, y))
        .or_else(|| literals(&op, x, y, a, b))
        .or_else(|| tuples(&op, x, y))
}

fn neg(x: Col) -> Col {
    Not(x).col()
}
fn boolean(n: usize, b: bool) -> Col {
    Lit(n, Bv::bool(b)).col()
}
fn ones(n: usize, w: usize) -> Col {
    Lit(n, Bv::ones(w)).col()
}

fn special(op: &Op, x: Col, y: Col) -> Step {
    let (n, w) = (x.n(), x.w());
    if x == y {
        match op {
            And(..) => hit!(andSelf(n,w,x): x),
            Or(..) => hit!(orSelf(n,w,x): x),
            Xor(..) => hit!(xorSelf(n,w,x): zero(n,w)),
            Eq(..) => hit!(eqSelf(n,w,x): boolean(n,true)),
            Ult(..) => hit!(ultSelf(n,w,x): zero(n,1)),
            Sub(..) => hit!(subSelf(n,w,x): zero(n,w)),
            _ => None,
        }
    } else if matches!(op, And(..) | Or(..) | Xor(..)) && x.op() == Not(y) {
        comm(op, x, y)
    } else if y.op() == Not(x) {
        match op {
            And(..) => hit!(andNot(n,w,x): zero(n,w)),
            Or(..) => hit!(orNot(n,w,x): ones(n,w)),
            Xor(..) => hit!(xorNot(n,w,x): ones(n,w)),
            _ => None,
        }
    } else {
        None
    }
}

fn comm(op: &Op, x: Col, y: Col) -> Step {
    let (n, w) = (x.n(), x.w());
    match op {
        And(..) => hit!(andComm(n,w,x,y): And(y,x).col()),
        Or(..) => hit!(orComm(n,w,x,y): Or(y,x).col()),
        Xor(..) => hit!(xorComm(n,w,x,y): Xor(y,x).col()),
        Add(..) => hit!(addComm(n,w,x,y): Add(y,x).col()),
        Eq(..) => hit!(eqComm(n,w,x,y): Eq(y,x).col()),
        Mul(..) => hit!(mulComm(n,w,x,y): Mul(y,x).col()),
        _ => None,
    }
}

fn bit(op: &Op, x: Col, y: Col) -> Step {
    if x.w() != 1 {
        return None;
    }
    let n = x.n();
    match op {
        Eq(..) => hit!(eqBit(n,x,y): neg(Xor(x,y).col())),
        Ult(..) => hit!(ultBit(n,x,y): And(neg(x),y).col()),
        Add(..) => hit!(addBit(n,x,y): Xor(x,y).col()),
        Sub(..) => hit!(subBit(n,x,y): Xor(x,y).col()),
        Mul(..) => hit!(mulBit(n,x,y): And(x,y).col()),
        Udiv(..) => hit!(divBit(n,x,y): And(x,y).col()),
        Umod(..) => hit!(modBit(n,x,y): And(x,neg(y)).col()),
        _ => None,
    }
}

fn literals(op: &Op, x: Col, y: Col, a: Option<Bv>, b: Option<Bv>) -> Step {
    let (n, w) = (x.n(), x.w());
    match (a, b) {
        (None, None) => None,
        (Some(a), None) => match op {
            Ult(..) if a.not().is_zero() => hit!(ultOnes(n,w,y): zero(n,1)),
            Udiv(..) if a.is_zero() => hit!(zeroDiv(n,w,y): x),
            Umod(..) if a.is_zero() => hit!(zeroMod(n,w,y): x),
            _ => comm(op, x, y),
        },
        (Some(a), Some(b)) => {
            let (name, c) = match op {
                And(..) => ("foldAnd", a.and(&b)),
                Or(..) => ("foldOr", a.or(&b)),
                Xor(..) => ("foldXor", a.xor(&b)),
                Eq(..) => ("foldEq", Bv::bool(a == b)),
                Ult(..) => ("foldUlt", Bv::bool(a < b)),
                Add(..) => ("foldAdd", a.add(&b)),
                Sub(..) => ("foldSub", a.sub(&b)),
                Mul(..) => ("foldMul", a.mul(&b)),
                Udiv(..) => ("foldUdiv", a.div_mod(&b).0),
                Umod(..) => ("foldUmod", a.div_mod(&b).1),
                _ => unreachable!(),
            };
            Some(Rule(name, args![n, w, a, b], Lit(n, c).col()))
        }
        (None, Some(b)) if b.is_zero() => match op {
            And(..) => hit!(andZero(n,w,x): y),
            Or(..) => hit!(orZero(n,w,x): x),
            Xor(..) => hit!(xorZero(n,w,x): x),
            Ult(..) => hit!(ultZero(n,w,x): zero(n,1)),
            Add(..) => hit!(addZero(n,w,x): x),
            Sub(..) => hit!(subZero(n,w,x): x),
            Mul(..) => hit!(mulZero(n,w,x): y),
            Udiv(..) => hit!(divZero(n,w,x): y),
            Umod(..) => hit!(modZero(n,w,x): x),
            _ => None,
        },
        (None, Some(b)) => match op {
            And(..) if b.not().is_zero() => hit!(andOnes(n,w,x): x),
            Or(..) if b.not().is_zero() => hit!(orOnes(n,w,x): y),
            Xor(..) if b.not().is_zero() => hit!(xorOnes(n,w,x): neg(x)),
            Ult(..) if matches!(x.op(), Index(..)) && b.as_usize().unwrap_or(usize::MAX) >= n => {
                hit!(ultIndex(n,w,b,OK,OK): boolean(n,true))
            }
            Mul(..) => {
                let s = power(&b)?;
                hit!(mulPow(n,w,s,x,OK): shl_small(x,s))
            }
            Udiv(..) => {
                let s = power(&b)?;
                hit!(divPow(n,w,s,x,OK): x.slice(s,w))
            }
            Umod(..) => {
                let s = power(&b)?;
                hit!(modPow(n,w,s,x,OK): zero(n,w-s).app(x.slice(0,s)))
            }
            _ => None,
        },
    }
}

fn power(b: &Bv) -> Option<usize> {
    let mut nz = b.words().iter().enumerate().filter(|&(_, &w)| w != 0);
    let (i, &w) = nz.next()?;
    (w.is_power_of_two() && nz.next().is_none()).then_some(i * 64 + w.trailing_zeros() as usize)
}

// Split comparisons on tuples (app/literal). If tuple boundaries differ,
// favor the one giving a more balanced split.
fn tuples(op: &Op, x: Col, y: Col) -> Step {
    if !matches!(op, Eq(..) | Ult(..)) {
        return None;
    }
    let (n, w) = (x.n(), x.w());
    let cut = |x: Col| match x.op() {
        App(h, l) => Some((l.w().min(h.w()), l.w())),
        Lit(..) => Some((0, 0)),
        _ => None,
    };
    let l = cut(x)?.max(cut(y)?).1;
    if l == 0 {
        return None;
    }

    let h = w - l;
    let (xh, xl, yh, yl) = (x.slice(l, h), x.slice(0, l), y.slice(l, h), y.slice(0, l));
    let cmp = Eq(xh, yh).col();
    if matches!(op, Eq(..)) {
        hit!(eqSplit(n,h,l,x,y): And(cmp,Eq(xl,yl).col()).col())
    } else {
        hit!(ultSplit(n,h,l,x,y): Or(Ult(xh,yh).col(),And(cmp,Ult(xl,yl).col()).col()).col())
    }
}
