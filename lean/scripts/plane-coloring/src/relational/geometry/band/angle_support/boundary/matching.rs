//! Compute match terms:
//! mark → Boolean; note → (pipe, zone); side → (tones, cells).
use super::*;
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Mark,
    Note,
    Side,
}

impl Kind {
    pub(super) const ALL: [Self; 3] = [Self::Mark, Self::Note, Self::Side];
}

impl<V> Sel<V> {
    pub(super) fn kind(&self) -> Kind {
        match self {
            Sel::Mark(..) => Kind::Mark,
            Sel::Note(..) => Kind::Note,
            Sel::Side(..) => Kind::Side,
        }
    }
}

impl Sel<Bv> {
    /// Split packed selector into (challenge, expected answer). Use a
    /// dummy "expected true" field for Mark for uniformity.
    pub(super) fn pack(&self) -> Bv {
        match self {
            Sel::Mark(m) => Bv::bool(true).app(m),
            Sel::Note(i, q, z) => z.app(q).app(i),
            Sel::Side(b, t, c) => c.app(t).app(b),
        }
    }
}
impl Sel<Tm> {
    pub(super) fn pack(self) -> Tm {
        match self {
            Sel::Mark(m) => Tm::bool(true).app(m),
            Sel::Note(i, q, z) => z.app(q).app(i),
            Sel::Side(b, t, c) => c.app(t).app(b),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Adapter {
    pub node: bool,
    pub sym: &'static str,
    pub projection: &'static str,
    pub prefix: &'static str,
    pub kw: usize,
    pub xw: usize,

    /// Response terms in variables k,x,r (context, symbol, low part of selector)
    geo: [(usize, Tm); 3],
    /// Group jobs of that type (node only)
    ty: Option<Tm>,
}

impl Adapter {
    pub(super) fn new(i: &Instance, prefix: &str) -> Self {
        let (prefix, sym, projection) = match prefix {
            "N" => ("N", "N.Sym", "N.SymOK"),
            "E" => ("E", "E.Sym", "E.SymStatic"),
            _ => panic!("unsupported prefix {prefix}"),
        };
        let node = prefix == "N";
        let scalar = |name: &str| &i.scalars[&format!("{prefix}.{name}")];

        let wants = scalar("wants");
        let kw = wants.vars[0].w();
        let xw = wants.vars[2].w();
        assert_eq!(i.schema.w(sym), kw + xw);

        let k = Tm::var(kw, 0);
        let x = Tm::var(xw, 1);
        let m = Tm::var(wants.vars[1].w(), 2);
        let j = Tm::var(2, 2);
        let side = Tm::var(1, 2);
        let z = scalar("zone").at(&[k, x]);

        let geo = [
            (m.w(), wants.at(&[k, m, x])),
            (2, z.app(scalar("pipe").at(&[k, j, x]))),
            (1, scalar("cells").at(&[k, z, side]).app(scalar("stones").at(&[k, x, side]))),
        ];
        let ty = node.then(|| scalar("ty").at(&[k, Tm::zero(2)]));

        Adapter { node, sym, projection, prefix, kw, xw, geo, ty }
    }

    pub(super) fn ty(self) -> Tm {
        self.ty.unwrap()
    }

    pub(super) fn sw(self, kind: Kind) -> usize {
        let (w, e) = self.geo[kind as usize];
        w + e.w()
    }

    pub(super) fn matches(self, kind: Kind, k: Tm, x: Tm, sel: Tm) -> Tm {
        assert_eq!(sel.w(), self.sw(kind));
        let (w, e) = self.geo[kind as usize];
        let r = sel.resize(w);
        let ans = sel.extract(w, e.w());
        let response = crate::band_claims::sub(&[k, x, r])(e);
        if kind == Kind::Mark { response } else { response.eqb(ans) }
    }

    pub(super) fn split(self, key: Tm) -> (Tm, Tm) {
        (key.resize(self.kw), key.extract(self.kw, self.xw))
    }

    pub(super) fn evaluators(self) -> [Evaluator; 3] {
        self.geo.map(|(w, e)| Evaluator {
            rw: w,
            aw: e.w(),
            prog: Program::new(&[Tm::var(self.kw, 0), Tm::var(self.xw, 1), Tm::var(w, 2)], &[e]),
        })
    }
}

/// Native enumeration, for computing whitelists and deficits.
pub(super) struct Evaluator {
    rw: usize,
    aw: usize,
    prog: Program,
}

impl Evaluator {
    /// callback(selector position, symbol position) on matches.
    /// Selectors distinct.
    pub(super) fn run(&self, k: &Bv, sels: &[Bv], xs: &Column, mut hit: impl FnMut(usize, usize)) {
        if sels.is_empty() || xs.len() == 0 {
            return;
        }
        let mut by: BTreeMap<Bv, HashMap<Bv, usize>> = BTreeMap::new();
        for (i, s) in sels.iter().enumerate() {
            assert_eq!(s.w(), self.rw + self.aw);
            let ans = s.extract(self.rw, self.aw);
            assert!(by.entry(s.resize(self.rw)).or_default().insert(ans, i).is_none());
        }
        let n = xs.len();
        let ctx = Column::from_fn(k.w(), n, |_| k.clone());
        for (r, answers) in by {
            let arg = Column::from_fn(self.rw, n, |_| r.clone());
            let out = self.prog.eval(n, &[&ctx, xs, &arg]).pop().unwrap();
            for (j, a) in out.iter().enumerate() {
                if let Some(&i) = answers.get(&a) {
                    hit(i, j)
                }
            }
        }
    }
}
