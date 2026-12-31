//! Column-level peepholes.

use super::*;
use crate::relational_algebra::bits;

/// 2^k > m.
fn fits(k: usize, m: usize) -> bool {
    bits(m) <= k
}

fn guarded(y: Col, m: usize, t: Col) -> Col {
    let q = Ult(y, Lit(y.n(), Bv::new(y.w(), m)).col()).col();
    Mux(q, t, zero(y.n(), t.w())).col()
}

pub(super) fn lookup(x: Col, y: Col, slice: bool) -> Step {
    let (n, w, k, m) = (y.n(), x.w(), y.w(), x.n());

    // Shorten a query with high bits zero.
    if let App(a, b) = y.op()
        && is_zero(a)
    {
        return hit!(lookupShorter(n,w,a.w(),b.w(),m,x,b): x.lookup(b));
    }

    // Prefer the direct identity rewrite, e.g. even on an index or
    // literal table.
    let identity = matches!(y.op(), Index(..)) && fits(k, n - 1);
    let id = || hit!(lookupIndex(n,w,k,m,x,OK,OK): Drop(0,n,x).col());
    if identity && n == m {
        return id();
    }

    if let Some(c) = x.litval() {
        if c.is_zero() {
            return hit!(fromZero(n,w,k,m,y): zero(n,w));
        }
        let t = Lit(n, c.clone()).col();
        return if fits(k, m) {
            hit!(fromLit(n,w,k,m,c,y,OK): guarded(y,m,t))
        } else {
            hit!(fromLitFull(n,w,k,m,c,y,OK): t)
        };
    }

    match x.op() {
        Index(..) => {
            let t = y.slice(0, w);
            return if fits(k, m) {
                hit!(fromIndex(n,w,k,m,y,OK): guarded(y,m,t))
            } else {
                hit!(fromIndexFull(n,w,k,m,y,OK): t)
            };
        }
        // Also handle index slices. The following commutation is
        // opposite the extract pushdown rule, but here the new lookup
        // should itself be eliminated.
        Extract(s, _, a) if matches!(a.op(), Index(..)) => {
            return hit!(lookupExtract(n,a.w(),k,m,s,w,a,y): a.lookup(y).slice(s,w));
        }
        _ => {}
    }

    if identity {
        if n < m {
            return id();
        }
        return hit!(lookupIndexPad(n,w,k,m,x,OK): Cat(x,zero(n-m,w)).col());
    }
    if let Some(c) = y.litval() {
        let s = c.as_usize().unwrap_or(usize::MAX);
        if s >= m {
            return hit!(lookupHigh(n,w,k,m,c,x,OK,OK): zero(n,w));
        } else if n == 1 {
            return hit!(lookupSingle(w,k,m,s,x,OK,OK): Drop(s,1,x).col());
        }
    }

    if let Add(a, b) = y.op()
        && matches!(a.op(), Index(..))
        && let Some(s) = b.litval().and_then(|z| z.as_usize())
        && let Some(end) = s.checked_add(n)
        && end <= m
        && fits(k, end - 1)
    {
        return hit!(lookupOffset(n,w,k,m,s,x,OK,OK): Drop(s,n,x).col());
    }

    if m == n
        && let Sub(a, b) = y.op()
        && matches!(a.op(), Index(..))
        && let Some(d) = b.litval().and_then(|z| z.as_usize())
        && d < n
        && fits(k, n + d - 1)
    {
        let t = Cat(zero(d, w), Drop(0, n - d, x).col()).col();
        return hit!(lookupEarlier(n,w,k,d,x,OK): t);
    }

    if slice
        && let App(a, b) = x.op()
        && !rank_lookup(x, y)
    {
        return hit!(lookupApp(n,a.w(),b.w(),k,m,a,b,y): a.lookup(y).app(b.lookup(y)));
    }
    None
}

pub(super) fn rank(k: usize, x: Col, y: Col) -> Step {
    let (n, w, m) = (y.n(), x.w(), x.n());
    if is_zero(y) {
        return hit!(rankZero(n,w,k,m,x): zero(n,k));
    }
    let c = x.litval()?;
    let test = Ult(Lit(n, c.clone()).col(), y).col();
    hit!(rankLit(n,w,k,m,c,y): Mux(test,Lit(n,Bv::new(k,m)).col(),zero(n,k)).col())
}
