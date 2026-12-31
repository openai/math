//! Replay solver and extract claim logs, by stamp batch via Archive.

use super::*;

type Target = (Pred, Bv);

mod jobs;
pub(super) use jobs::{Batch, batch};

pub(super) struct Layout {
    pub death: Option<(crate::relational_algebra::Table, Vec<Stamp>)>,
    pub node: bool,
    pub symbol: usize,
    pub mark: usize,
    pub matcher: Option<match_mark::Matcher>,
}

/// Worker-safe setup.
struct Fields<'a> {
    death: Option<&'a [Stamp]>,
    node: bool,
    symbol: usize,
    mark: usize,
}

impl Local<'_> {
    /// Encode solver demand indices.
    fn marks(&mut self, ext: impl Fn(usize) -> Bv, w: usize) {
        let mut table = vec![None; 128];
        let d = |tag, m: Bv, i, x, y, z| {
            assert_eq!(m.w(), w);
            Some(Bv::pack(&[Bv::new(2, tag), m, ep(i), Bv::new(6, x), Bv::new(6, y), z]))
        };

        for i in 0..64 {
            if self.obl.need >> i & 1 != 0 {
                table[i] = d(0, ext(i), 0, 0, 0, Bv::zero(8));
            }
        }
        if !self.node() {
            for z in 0..self.geo.nz() {
                table[64 + z] = d(2, Bv::zero(w), 0, 0, 0, self.geo.encode(z));
            }
        }
        for (i, s) in self.ends.iter().enumerate() {
            for (j, (x, y)) in marks::blockers(s.e.t).into_iter().enumerate() {
                table[88 + 10 * i + j] = d(1, Bv::zero(w), i, x, y, Bv::zero(8));
            }
        }
        self.mark = table;

        let mut freq = [0usize; 128];
        for &mask in &self.obl.hit {
            marks::bits128(mask, |j| freq[j] += 1);
        }
        marks::bits128(self.obl.need, |j| self.order.push(j));
        self.order.sort_by_key(|&j| freq[j]);
    }
}

fn run(sink: &mut Logs, job: u32, l: Local, h: History, targets: &[Target]) {
    let mut out = Output { sink, job, selectors: Default::default() };
    reverse::run(&l, &h, targets, &mut out);
    if !out.selectors.is_empty() {
        let inputs = Column::from_fn(l.symbol_w, l.count(), |x| l.symbol[x].clone());
        out.sink.tasks.push(boundary::Task {
            job,
            key: l.key,
            base: l.base,
            inputs,
            sels: out.selectors.into_iter().collect(),
        });
    }
}

fn one(
    archive: &dyn Archive,
    layout: &Fields,
    top: Stamp,
    job: u32,
    targets: &[Target],
    data: Replay,
    sink: &mut Logs,
) {
    let cat = crate::geometry::band::catalog();
    let death = layout.death;
    if death.is_some() {
        sink.rwl.push(u32::try_from((top - 2) * 128 + data.key.resize(7).to_usize()).unwrap());
    }

    match data.job {
        Job::Node(input) => {
            assert!(layout.node);
            let t = input.t;
            let p: Vec<_> = (0..ty(t).p.len()).collect();
            let site = Site {
                e: End { t, p: &p, rev: false, track: Some(input.tunes) },
                port: Some((data.key.clone(), input.pair)),
            };
            let mut l = Local {
                death,
                archive,
                geo: Geo::new(0, None),
                z: vec![0; p.len()],
                ends: vec![site],
                obl: marks::Oblig::node(cat, input),
                key: data.key,
                symbol: p.iter().map(|&i| qval(t, short(i))).collect(),
                symbol_w: layout.symbol,
                mark: vec![],
                order: vec![],
                base: top + 1 - archive::NODE_RESERVE,
                top,
            };
            l.marks(data.mark, layout.mark);
            let mut h = History::new(&l);
            h.node(input);
            run(sink, job, l, h, targets);
        }

        Job::Pin { input, init, pins, symbol, port } => {
            assert!(!layout.node);
            let ends = input
                .ends
                .iter()
                .enumerate()
                .map(|(i, &e)| {
                    let (k, p) = port(i);
                    Site { port: Some((Bv::new(24, k), p)), e }
                })
                .collect();
            let mut l = Local {
                death,
                archive,
                geo: Geo::new(input.n, pins),
                z: input.z.iter().map(|v| v.index()).collect(),
                ends,
                obl: marks::Oblig::pin(cat, input),
                key: data.key,
                symbol: (0..input.z.len()).map(symbol).collect(),
                symbol_w: layout.symbol,
                mark: vec![],
                order: vec![],
                base: top + 1 - archive::PIN_RESERVE,
                top,
            };
            l.marks(data.mark, layout.mark);
            let mut h = History::new(&l);
            if input.joint.is_some() && input.ends.iter().all(|e| e.track.is_none()) {
                h.focus = Focus::new(&l, targets);
            }
            pinned::run(cat, input, init, &mut h);
            run(sink, job, l, h, targets);
        }
    }
}
