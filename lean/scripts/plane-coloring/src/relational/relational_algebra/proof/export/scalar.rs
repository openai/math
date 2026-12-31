//! Scalar top-level section.
use super::*;

impl Compiled {
    pub(super) fn scalar(&self, out: &mut Sink, layout: &Layout) {
        out.nat(self.tables.len());
        for f in &self.tables {
            out.nat(f.id());
            out.nat(layout.id(f.col()));
        }

        out.nat(self.terms.len());
        for &t in &self.terms {
            node(out, t);
        }

        out.nat(self.bridges.len());
        for &(t, n) in &self.bridges {
            out.nat(t.id());
            out.nat(n);
            out.nat(bits(n));
            out.nat(layout.id(t.unary(n)));
        }
        out.nat(self.checks.len());
        for th in &self.checks {
            out.nat(th.id());
            out.nat(th.concl().id());
            out.nat(th.check_size().unwrap());
        }
        out.nat(self.sorted.len());
        for f in &self.sorted {
            out.nat(f.id());
        }
        out.nat(self.unfolds.len());
        for f in &self.unfolds {
            out.nat(f.id());
            out.nat(f.body().id());
        }

        for th in &self.thms {
            assert!(th.get().vars.len() + th.get().hyps.len() <= 100_000, "too many arguments");
        }
        render::emit(out, &self.pfs, &self.thms);

        // Metadata retained for importers
        let terms = Tm::postorder(self.roots.terms.iter().copied());
        let mut tables = self.roots.tables.clone();
        out.nat(terms.len());
        for t in terms {
            out.nat(t.id());
            if let Node::Row(f, _) | Node::Rank(f, _) = t.node() {
                tables.insert(f);
            }
        }
        out.nat(tables.len());
        for f in tables {
            out.nat(f.id());
        }
        out.nat(self.roots.thms.len());
        for th in &self.roots.thms {
            out.nat(th.id());
        }
    }
}

fn node(out: &mut Sink, t: Tm) {
    assert!(t.w() <= 1 << 20);
    let node = t.node();
    out.nat(t.id());
    if let Node::Extract(s, _, _) = node {
        assert!(s <= 1 << 20);
    }
    let mut args = vec![];
    node.clone().map(|a| args.push(a));
    let mut head = |i, params: &[usize]| {
        out.nat(i);
        for &k in params {
            out.nat(k);
        }
    };
    match node {
        Node::Var(w, i) => head(0, &[w, i]),
        Node::Lit(k) => {
            head(1, &[k.w()]);
            out.big(k.words());
        }
        Node::Row(f, x) => head(2, &[f.w(), x.w(), f.id()]),
        Node::Rank(f, _) => head(3, &[f.w(), f.bits(), f.id()]),
        Node::Extract(s, l, x) => head(4, &[x.w(), s, l]),
        Node::Mux(_, x, _) => head(5, &[x.w()]),
        Node::Not(x) => head(6, &[x.w()]),
        Node::App(x, y) => head(7, &[x.w(), y.w()]),
        Node::And(x, _) => head(8, &[x.w()]),
        Node::Or(x, _) => head(9, &[x.w()]),
        Node::Xor(x, _) => head(10, &[x.w()]),
        Node::Eq(x, _) => head(11, &[x.w()]),
        Node::Ult(x, _) => head(12, &[x.w()]),
        Node::Add(x, _) => head(13, &[x.w()]),
        Node::Sub(x, _) => head(14, &[x.w()]),
        Node::Mul(x, _) => head(15, &[x.w()]),
        Node::Call(..) => panic!("offline-only External cannot be exported"),
        Node::Udiv(x, _) => head(16, &[x.w()]),
        Node::Umod(x, _) => head(17, &[x.w()]),
        Node::Shl(x, y) => head(18, &[x.w(), y.w()]),
        Node::Lshr(x, y) => head(19, &[x.w(), y.w()]),
    }
    out.nat(args.len());
    for a in args {
        out.nat(a.id());
    }
}
