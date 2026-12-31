//! Catalog: column syntax shared across jobs.
use super::*;
use std::ops::Range;

const W_MAX: usize = 1 << 20;
const PACK_MAX: usize = 1 << 27;

pub(super) struct Layout {
    map: HashMap<Col, Range<usize>>,
    cfg: BackendConfig,
    total: usize,
}

impl Layout {
    fn chunk(&self, c: Col, d: col::Data) -> usize {
        if d.one_chunk() {
            assert!(c.n() * c.w().max(1) <= PACK_MAX);
            c.n().max(1)
        } else if c.w() == 0 {
            // Emit Col.lit instead.
            c.n().max(1)
        } else {
            c.grid(&self.cfg).min(PACK_MAX / c.w())
        }
    }

    pub(super) fn new(p: &Compiled, cfg: &BackendConfig) -> Self {
        let mut result = Self { map: HashMap::new(), cfg: *cfg, total: 0 };
        for &c in &p.cols {
            assert!(c.w() <= W_MAX && c.n() < 1 << 40, "column shape out of range");
            let k = match c.op() {
                col::Op::Data(d) => 2 * c.n().div_ceil(result.chunk(c, d)).max(1) - 1,
                _ => 1,
            };
            let start = result.total;
            result.total = result.total.checked_add(k).unwrap();
            result.map.insert(c, start..result.total);
        }
        result
    }

    pub(super) fn range(&self, c: Col) -> Range<usize> {
        self.map[&c].clone()
    }
    pub(super) fn id(&self, c: Col) -> usize {
        self.map[&c].end - 1
    }

    /// Catalog nodes in order; concatenate chunks of each data column
    /// into one backend node.
    pub(super) fn emit(&self, out: &mut Sink, cols: &[Col], payload: &mut Payload) {
        out.nat(self.total);

        let mut refs = vec![0; self.total];
        for c in cols {
            for x in c.op().args() {
                refs[self.id(x)] += 1;
            }
        }
        let mut o = Writer { out, payload, refs, size: Vec::with_capacity(self.total) };
        for &c in cols {
            use col::Op::*;
            let op = c.op();
            if let Data(d) = op {
                if c.w() == 0 && !d.one_chunk() {
                    o.node(c.n(), 0, &[]);
                    o.out.nat(1);
                    o.out.big(&[]);
                } else {
                    o.data(d, 0, c.n(), self.chunk(c, d));
                }
                assert_eq!(o.size.len(), self.id(c) + 1);
                continue;
            }
            let args: Vec<_> = op.args().into_iter().map(|x| self.id(x)).collect();
            o.node(c.n(), c.w(), &args);
            match op {
                Data(..) => unreachable!(),
                Index(..) => o.out.nat(0),
                Lit(_, k) => {
                    o.out.nat(1);
                    o.out.big(k.words());
                }
                Lookup(..) => o.out.nat(2),
                Rank(..) => o.out.nat(3),
                Extract(s, ..) => {
                    assert!(s <= W_MAX);
                    o.out.nat(4);
                    o.out.nat(s);
                }
                Mux(..) => o.out.nat(5),
                Not(..) => o.out.nat(6),
                App(..) => o.out.nat(7),
                And(..) => o.out.nat(8),
                Or(..) => o.out.nat(9),
                Xor(..) => o.out.nat(10),
                Eq(..) => o.out.nat(11),
                Ult(..) => o.out.nat(12),
                Add(..) => o.out.nat(13),
                Sub(..) => o.out.nat(14),
                Mul(..) => o.out.nat(15),
                Udiv(..) => o.out.nat(16),
                Umod(..) => o.out.nat(17),
                Shl(..) => o.out.nat(18),
                Lshr(..) => o.out.nat(19),
                Cat(..) => o.out.nat(20),
                Drop(offset, ..) => {
                    o.out.nat(21);
                    o.out.nat(offset);
                }
            }
        }
    }
}

struct Writer<'a> {
    out: &'a mut Sink,
    payload: &'a mut Payload,
    refs: Vec<usize>,
    size: Vec<usize>,
}

impl Writer<'_> {
    fn node(&mut self, n: usize, w: usize, args: &[usize]) -> usize {
        // Bound inline complexity; also alias some highly reused expressions.
        let id = self.size.len();
        let s = 1 + args.iter().map(|&a| self.size[a]).sum::<usize>();
        let alias = s >= 48 || s >= 6 && s.saturating_mul(self.refs[id]) >= 64;
        self.size.push(if alias { 0 } else { s });
        self.out.nat(alias as usize);
        self.out.nat(n);
        self.out.nat(w);
        self.out.nat(args.len());
        for &a in args {
            self.out.nat(a);
        }
        id
    }

    fn data(&mut self, data: col::Data, start: usize, n: usize, chunk: usize) -> usize {
        let w = data.w();
        if n <= chunk {
            let id = self.node(n, w, &[]);
            self.out.nat(22);
            self.out.nat(self.payload.intern(data, start, n));
            id
        } else {
            let k = n.div_ceil(chunk) / 2 * chunk;
            let a = self.data(data, start, k, chunk);
            let b = self.data(data, start + k, n - k, chunk);
            let id = self.node(n, w, &[a, b]);
            self.out.nat(20);
            id
        }
    }
}
