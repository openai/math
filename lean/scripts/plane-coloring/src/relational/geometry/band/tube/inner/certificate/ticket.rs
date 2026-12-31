//! Ticket unary exclusions. Project to profiles
//! (alphabet, filter, mask); check each valid value against its
//! filter if masked.

use super::*;
use projection::Dict;

#[derive(Clone, Copy)]
struct Profiles {
    dict: Dict<3>,
    alphabet: Alphabet,
    allows: Name,
}

impl Profiles {
    /// At profile and value, if bit then disallowed.
    fn excludes(self, t: Tools, id: Tm, x: Tm) -> Tm {
        let [a, r, m] = self.dict.row(id);
        let val = self.alphabet.value(a, x);
        imp(resolution::bit(m, x), t.field(self.allows, &[r, val]).not())
    }

    fn length(self, id: Tm) -> Tm {
        self.alphabet.length.row(self.dict.row(id)[0])
    }

    fn lemma(self, t: Tools) -> Thm {
        let n = self.dict.n();
        let id = Tm::index(n);
        let x = Tm::var(7, 1);
        let l = self.length(id);
        let mut p = Proof::new(&[id.below(n), x.ult(l)]);

        // Join with codes < length.
        let codes = Frame::new(128, p.bound(x, 128), vec![Tm::index(128).resize(7)]);
        let hi = l.app(Tm::bool(false));
        let key = |x: Tm| x.app(Tm::bool(true));
        p.le_zero_left(key(x));
        p.le_suffix(x, l, Tm::bool(true), Tm::bool(false));

        let pairs = rows(n, id)
            .bandjoin(&codes, &mut p, Tm::zero(8), hi, key(Tm::var(7, 0)), I::MAX)
            .unwrap();
        eprintln!("tube profiles {} pairs {}", n, pairs.n());

        let ok = self.excludes(t, id, x);
        p.check_on(&pairs, ok);
        p.prove(ok)
    }
}

struct Kit<'a> {
    t: Tools<'a>,
    leaf: resolution::Leaf,
    sites: Table,
}

fn ix(d: Data) -> Tm {
    d.pivot.resize(2).sub(idx(1))
}

impl Task for Kit<'_> {
    fn build(&self, s: &mut Session) {
        let a = s.root();
        let site = self.sites.row(s.ix());
        self.t.pos.cite(s, site);
        s.project(a, "T.trial_zone");
        let corner = ix(self.leaf.data(s.ix()));
        s.call(a, "T.trial_pipe", corner);
    }

    fn prove(&self, b: &Builder) -> Thm {
        let t = self.t;
        let labels = t.labels();
        let n = self.leaf.n;
        let cases = |d: Data| from_fn::<_, 5, _>(|i| d.pivot_is(i));

        let hyps = b.query().hyps();
        let mut p = Proof::new(&hyps);
        crate::joins::saturate(&mut p, &hyps);

        // Build profiles, check references at each leaf.
        let (zones, pipes, ok) = {
            let i = Tm::index(n);
            let d = self.leaf.data(i);
            let x = labels.decode(d);
            let z_key = [x.b, t.field("T.region", &[x.test()]), d.mask];
            let q_key = [
                labels.alpha(x.b, d.fields[0], ix(d)),
                t.field("T.atCorner", &[x.test(), ix(d)]),
                d.mask,
            ];

            let z = d.pivot_is(0);
            let zones = Profiles {
                dict: Dict::new(n, z, z_key),
                alphabet: labels.za,
                allows: "T.allowZone",
            };
            let pipes = Profiles {
                dict: Dict::new(n, z.not(), q_key),
                alphabet: labels.qa,
                allows: "T.allowPipe",
            };

            let ok = Tm::all(&[
                t.pos.earlier(self.sites.row(i), d),
                d.concrete(15),
                Tm::any(&cases(d)),
                imp(z, zones.dict.covers(i, z_key)),
                imp(z.not(), d.concrete(0).and(pipes.dict.covers(i, q_key))),
            ]);
            (zones, pipes, p.check_at(n, b.ix(), &[], ok))
        };

        let hz = zones.lemma(t);
        let hq = pipes.lemma(t);

        let d = self.leaf.data(b.ix());
        let a = labels.actual(b.key());
        a.reveal(&mut p, d, 15);
        p.each(&cases(d), |p, i| {
            d.learn_bit(p, &a.fields(), i);

            let (profile, lemma) = if i == 0 { (zones, hz) } else { (pipes, hq) };
            let id = profile.dict.id(b.ix());
            let x = a.fields()[i];
            assert!(p.knows(x.ult(profile.length(id))));
            let excluded = p.learn(lemma, crate::band_claims::sub(&[id, x]));

            let mut roots = hyps.clone();
            roots.extend([ok, excluded]);
            crate::joins::saturate(p, &roots);
            assert!(p.contradiction());
        });

        p.prove(Tm::bool(false))
    }
}

pub(super) fn add<'a>(g: Group<'_, 'a>, p: &mut Register<'a>) {
    g.add(p, Kit { t: g.f.tools, leaf: g.leaf(), sites: g.sites() });
}
