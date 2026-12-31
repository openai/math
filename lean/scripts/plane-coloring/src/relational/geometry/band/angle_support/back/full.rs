//! Retrograde-mode Pack wiring.
//!
//! We expose a synthetic target claim valid for every job, at its top
//! stamp. The interface to callers is negative: it's meant for citing
//! bans on keys *known* to be refuted, not as a filter to select surviving
//! keys. In the compact pack this synthetic claim is gone; only actual
//! proved negative conclusions can be used.
//!
//! BackwardPass tokens are batched by stamp. An intermediate batch collects them
//! across target predicates to reduce replay work. Each job is processed
//! on its subset by rerunning the solver and choosing reasons. Demands
//! outside that computation go to "prior" claims, to invoke on exact keys
//! known missing initially. Also to the boundary service to exclude Sym
//! witnesses outside our universe of consideration.

use super::*;

fn prior(prefix: &str, p: Pred) -> String {
    format!("ang/{prefix}/{p:?}/Prior")
}

pub(super) fn register<'a>(
    pack: &mut Pack<'a>,
    instance: &Instance,
    prefix: &str,
    layout: replay::Layout,
    archive: Box<dyn Archive + 'a>,
) {
    let n = archive.len();
    let rw = pack.rank_w();
    assert!(crate::relational_algebra::bits(n) <= 32);
    let stamp = crate::relational_algebra::Table::lit(Column::from_fn(rw, n, |j| {
        Bv::new(rw, archive.stamp(j as u32))
    }));
    let sizes = Pred::TARGET.map(|p| pack.schema().w(&p.name(prefix)));
    let payload = *sizes.iter().max().unwrap();
    let batch_w = 32 + payload + 2;
    let batch = format!("ang/{prefix}/dispatch");
    let valid = |job: Tm| job.ult(Tm::nat(32, n));

    for (tag, p) in Pred::TARGET.into_iter().enumerate() {
        let w = sizes[tag];
        let name = target(prefix, p);
        let pred = p.name(prefix);
        let ix = Tm::var(32 + w, 1);
        let job = ix.resize(32);
        let claim = Claim {
            ix_w: 32 + w,
            rank: stamp.row(job),
            priority: 0,
            valid: valid(job),
            guard: pack.schema().key(&pred).eqb(ix.extract(32, w)),
            effect: Tm::bool(false),
            pred,
        };
        pack.add(&name, claim, |_| {});
        let batch = batch.clone();
        pack.custom(&name, move |_, _, xs| {
            let tag = Bv::new(2, tag);
            let ys =
                Column::from_fn(batch_w, xs.len(), |i| tag.app(&xs.get(i).resize(32 + payload)));
            vec![(batch.clone(), ys)]
        });
    }

    for p in Pred::PRIOR {
        let pred = p.name(prefix);
        let w = pack.schema().w(&pred);
        let ix = Tm::var(rw + w, 1);
        let claim = Claim {
            ix_w: rw + w,
            rank: ix.resize(rw),
            priority: 0,
            valid: Tm::bool(true),
            guard: pack.schema().key(&pred).eqb(ix.extract(rw, w)),
            effect: Tm::bool(false),
            pred,
        };
        pack.add(&prior(prefix, p), claim, |s| s.invoke(s.root()));
    }
    let boundary = boundary::register_full(pack, instance, prefix);

    let job = Tm::var(batch_w, 1).resize(32);
    pack.add(
        &batch,
        Claim {
            ix_w: batch_w,
            rank: stamp.row(job).sub(Tm::nat(rw, 1)),
            priority: 0,
            valid: valid(job),
            guard: Tm::bool(false),
            effect: Tm::bool(true),
            pred: Pred::Has.name(prefix),
        },
        |_| {},
    );
    let prefix = prefix.to_string();

    pack.custom(&batch, move |_, id, xs| {
        let start = std::time::Instant::now();
        let mut tasks = replay::Batch::new();
        for x in xs.iter() {
            let job = x.resize(32).to_usize() as u32;
            let i = x.extract(32 + payload, 2).to_usize();
            tasks.entry(job).or_default().push(Pred::TARGET[i], x.extract(32, sizes[i]));
        }
        let jobs = tasks.len();
        let mut sink = Logs { skip: true, ..Logs::default() };
        replay::batch(archive.as_ref(), &layout, tasks, &mut sink);

        eprintln!(
            "{} rank {} replay of {jobs} jobs, {:.2}s: {:?}",
            id.name,
            id.rank.to_usize(),
            start.elapsed().as_secs_f64(),
            sink.counts
        );

        let mut demands = boundary.demand(sink.tasks);
        if !sink.root.is_empty() {
            sink.root.sort_unstable();
            sink.root.dedup();
            let v = Column::from_fn(40, sink.root.len(), |i| Bv::new(40, sink.root[i]));
            for name in crate::geometry::band::edge::forward::root::BANS {
                demands.push((name.into(), v.clone()));
            }
        }
        if !sink.rwl.is_empty() {
            let w = rw + 7;
            demands.push((
                "E.RWL".into(),
                Column::from_fn(w, sink.rwl.len(), |i| Bv::new(w, sink.rwl[i] as usize)),
            ));
        }
        for (why, log) in sink.rows {
            let name = prior(&prefix, why.pred());
            let ys = Column::from_fn(rw + log.key.w(), log.key.len(), |i| {
                log.key.get(i).app(&Bv::new(rw, log.rank[i] as usize))
            });
            demands.push((name, ys));
        }
        demands
    });
}
