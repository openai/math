//! Operations for evaluating temporary expressions during join planning.

use super::*;

/// A unary operation supplied by a query planner.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct External(usize);

struct Entry {
    input_w: usize,
    output_w: usize,
    eval: Rc<dyn Fn(&Column) -> Column>,
}

thread_local! {
    static OPS: RefCell<Vec<Entry>> = RefCell::default();
}

impl External {
    /// Callback must be a pure pointwise function, returned column same
    /// length. (Can, of course, use caches.) Keep evaluation acyclic.
    /// It should not re-enter planning/cache construction; capturing and
    /// evaluating `Program` or `Decision` is OK, including nested calls.
    ///
    /// Callback persists for thread lifetime.
    pub fn new(
        input_w: usize,
        output_w: usize,
        eval: impl Fn(&Column) -> Column + 'static,
    ) -> Self {
        OPS.with_borrow_mut(|ops| {
            ops.push(Entry { input_w, output_w, eval: Rc::new(eval) });
            Self(ops.len() - 1)
        })
    }

    pub fn input_w(self) -> usize {
        OPS.with_borrow(|ops| ops[self.0].input_w)
    }
    pub fn output_w(self) -> usize {
        OPS.with_borrow(|ops| ops[self.0].output_w)
    }

    pub fn call(self, x: Tm) -> Tm {
        Node::Call(self, x).tm()
    }

    pub fn eval(self, arg: &Column) -> Column {
        assert_eq!(arg.w(), self.input_w());
        let f = OPS.with_borrow(|ops| ops[self.0].eval.clone());
        let ans = f(arg);
        assert_eq!(ans.len(), arg.len());
        assert_eq!(ans.w(), self.output_w());
        ans
    }
}

// Gather needed lanes, invoke on those lanes, scatter.
#[inline(never)]
pub(super) fn run(op: External, x: Slot, r: Slot, n: usize, mem: &mut [u64], mask: Option<u64>) {
    let mut arg = Column::with_capacity(x.w, n);
    let mut small = [0; 8];
    let mut large = vec![];
    let buf = if x.limbs <= small.len() {
        &mut small[..x.limbs]
    } else {
        large.resize(x.limbs, 0);
        &mut large[..]
    };
    let lanes = (0..n).filter(|&i| mask.is_none_or(|m| (m >> i) & 1 != 0));
    for i in lanes.clone() {
        for (j, a) in buf.iter_mut().enumerate() {
            *a = mem[(x.base + j) * n + i];
        }
        arg.push_words(buf);
    }
    let out = op.eval(&arg);
    for (k, i) in lanes.enumerate() {
        for j in 0..r.limbs {
            mem[(r.base + j) * n + i] = out.word(k, j);
        }
    }
}

#[test]
fn nested() {
    let x = Tm::var(16, 0);
    let mut t = x;
    for _ in 0..3 {
        let inner = Decision::new(&[x], &[(x.extract(0, 1), Some(t))]);
        let f = External::new(16, 16, move |arg| {
            let mut out = Column::new(16);
            inner.eval(arg.len(), &[arg], |_, r| {
                out.push(&r.map_or(Bv::zero(16), |(_, v)| v.unwrap()));
            });
            out
        });
        t = f.call(x);
    }
    let n = 333;
    let vals = Column::from_fn(16, n, |i| Bv::new(16, i));
    let p = Program::new(&[x], &[t]);
    for _ in 0..2 {
        let out = &p.eval(n, &[&vals])[0];
        for i in 0..n {
            assert_eq!(out.get(i).to_usize(), if i % 2 == 0 { i } else { 0 });
        }
    }
}
