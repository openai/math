//! Sparse static adjacent-slot arc candidates.

use super::*;

/// Atlas ray IDs as indices.
pub struct Adj {
    pub rays: Vec<Ray>,
    pub spine: Vec<std::ops::Range<usize>>,
    /// Sorted neighbors at +60 degrees.
    pub right: Vec<Vec<usize>>,
}

pub fn adjacency() -> &'static Adj {
    static CACHE: std::sync::OnceLock<Adj> = std::sync::OnceLock::new();
    CACHE.get_or_init(|| {
        let mut rays = vec![];
        let mut spine = vec![];
        let source = crate::geometry::band::source();
        for ys in source.rays() {
            let i = rays.len();
            rays.extend(ys);
            spine.push(i..rays.len());
        }
        let mut left = vec![vec![]; rays.len()];
        let mut right = vec![vec![]; rays.len()];
        for (a, ys) in spine.iter().enumerate() {
            let pair = crate::geometry::band::book().sp[a].map(|side| &source.pair[side.t]);
            for y in ys.clone() {
                let d = (rays[y].d + 2) % 12;
                let first = rays[ys.clone()].partition_point(|z| z.d < d) + ys.start;
                for z in first..ys.end {
                    if rays[z].d != d {
                        break;
                    }
                    if (0..2).all(|i| pair[i][rays[z].q[i]][10].get(rays[y].q[i])) {
                        right[y].push(z);
                        left[z].push(y);
                    }
                }
            }
        }
        Adj { rays, spine, right }
    })
}

/// Also used for adjacent-slot whitelists after removing root losses.
pub fn adj_base<'a>(
    pack: &mut Pack<'a>,
    i: &'a Instance,
    name: &str,
    rank: Tm,
    valid: Tm,
    effect: Tm,
    losses: bool,
) {
    let k = pack.schema().key(PAIR);
    let ix = Tm::var(SP, 1);
    let (z, g, y) = unpack_pair(k);
    pack.add(
        name,
        Claim {
            pred: PAIR.into(),
            ix_w: SP,
            rank,
            priority: if losses { 101 } else { 5 },
            valid,
            guard: k.resize(SP).eqb(ix).and(g.eqb(ten())),
            effect,
        },
        move |s| {
            if losses {
                let a = s.root();
                s.invoke_at(a, "E.RootBan");
            }
            for a in s.project(s.root(), "E.pair_facts") {
                s.project(a, "E.SymStatic");
                s.cite(a, RWL, rank.app(ix));
            }
            for r in [false, true] {
                s.call(s.root(), "E.pair_port", Tm::bool(r));
            }
        },
    );
    pack.certify_with_dynamic(name, move |b| {
        factor::prove_dynamic(b.query(), |e| {
            let yd = d(i, y);
            let zd = d(i, z);

            // Learn that the slots go together.
            let after = Table::lit(Column::from_fn(GAP, 1 << GAP, |i| Bv::new(GAP, (i + 2) % 12)));
            let ds = e.scan(yd.app(zd))?;
            let ds = e.tighten(&ds)?;
            e.learn(&ds, zd.eqb(after.row(yd)))?;

            // Rays through adjacent slots; join on spine and second slot.
            // Restrict to live rays, then project to the first end.
            let q = |x, r| i.scalars["Raw.q"].at(&[x, Tm::bool(r)]);
            let mut side = |x| -> Step<_> {
                let k = q(x, false);
                let dom = e.scan(x)?;
                let dom = e.tighten(&dom)?;
                let full = e.select(&dom, &[ix, zd, k, q(x, true), x])?;
                let short = e.distinct(&full, &[ix, zd, k])?;
                Ok((full, short))
            };
            let (yy, y0) = side(y)?;
            let (zz, z0) = side(z)?;

            // Join and check static compatibility at first end.
            let slots = e.join(&y0, &z0, &[ix, zd])?;
            let good = e.tighten(&slots)?;
            let one = e.join(&yy, &good, &[ix, zd, q(y, false)])?;
            let two = e.join(&zz, &one, &[ix, zd, q(z, false)])?;

            // Second end, then adjacency listing.
            let end = *b.query().pos.last().unwrap();
            e.focus(&[b.claim().guard]);
            let checked = e.filter(&two, &[end])?;
            let missing = e.filter(&checked, &[b.claim().effect.not()])?;
            e.filter_dynamic(&missing, &b.query().cfg.dynamic.keys().copied().collect::<Vec<_>>())?;
            Ok(())
        })
    });
}
