//! Scheduling. Preserve trace choices by retracing with all original
//! queries at each base used.

use super::*;

struct Batch<'a> {
    site: Site<'a>,
    asks: Vec<Query>,
    goals: Vec<(Query, I)>,
}

fn schedule<'a>(sites: &[Site<'a>], demand: &Column, rows: &[(I, Query)]) -> Vec<Vec<Batch<'a>>> {
    let mut goals = vec![vec![]; sites.len()];
    for (i, &(site, q)) in rows.iter().enumerate() {
        goals[site].push((q, i));
    }
    let asks: BTreeMap<_, _> = trace::group(sites, demand).into_iter().collect();
    let mut work = BTreeMap::<I, Vec<_>>::new();
    for (id, mut asks) in asks {
        let mut goals = std::mem::take(&mut goals[id]);
        if goals.is_empty() {
            continue;
        }

        goals.sort_unstable();
        asks.retain(|q| goals.binary_search_by_key(&q.base, |x| x.0.base).is_ok());
        let site = sites[id];
        work.entry(site.job.data.sq).or_default().push(Batch { site, asks, goals });
    }
    assert!(goals.iter().all(Vec::is_empty));
    let mut work: Vec<_> = work.into_values().collect();
    work.sort_by_key(|bs| std::cmp::Reverse(bs.iter().map(|b| b.asks.len()).sum::<I>()));
    work
}

type Stats = [u64; 16];

fn run(bs: &[Batch]) -> (Booklet, Stats) {
    let mut first = Some(bs[0].site.grid());
    let sites: Vec<_> = bs.iter().map(|b| b.site).collect();
    let mut cat = Catalog::new(first.as_ref().unwrap(), &sites);
    let mut solver = Solver::new();
    let mut stages = vec![];
    let mut answers = vec![];
    let mut pool = Pool::default();

    solver.stage(0);
    Warm::gaps(&mut solver, cat.zones.len());

    for b in bs {
        solver.stage(stages.len());
        let g = first.take().unwrap_or_else(|| b.site.grid());
        let (trace, _) = trace::trace(b.site, &g, &b.asks);
        let v = View::new(&cat, &g);
        let stage = v.stage(b.site.id);
        stage.restrict(&mut solver);
        stages.push(stage);
        bars::seed(&mut solver, &v, &trace);
        play::solve(&v, &mut solver, &mut pool, &trace, &b.goals, &mut answers);
    }

    cat.tickets = pool.list;
    let mut stats = [0; 16];
    stats[..4].copy_from_slice(&solver.stats());
    stats[4] = cat.tickets.len() as u64;
    stats[5] = answers.len() as u64;
    stats[6] = stages.len() as u64;

    let mut roots: Vec<_> = answers.iter().map(|a| a.proof).collect();
    let proof = solver.slim(&mut roots);
    for (a, r) in answers.iter_mut().zip(roots) {
        a.proof = r;
    }

    stats[7] = proof.len() as u64;
    for item in &proof {
        let j = match &item.step {
            conflict::Step::Leaf(l) => match l {
                Leaf::Domain => 8,
                Leaf::Ticket => 9,
                Leaf::Gap => 10,
                Leaf::Bridge { .. } => 11,
                Leaf::Pair => 12,
                Leaf::Need { .. } => 13,
                Leaf::Exit(_) => 14,
            },
            conflict::Step::Merge(..) => 15,
        };
        stats[j] += 1;
    }

    (Booklet { cat, stages, proof, answers }, stats)
}

/// `rows` compact ban rows (site, query), a subset of demand.
pub fn all(sites: &[Site], demand: &Column, rows: &[(I, Query)]) -> Vec<Booklet> {
    let mut work = schedule(sites, demand, rows);
    let mut stats = [0; 16];
    let out = par(&mut work, || (), |_, _, bs| run(bs))
        .into_iter()
        .map(|(book, r)| {
            for (x, y) in stats.iter_mut().zip(r) {
                *x += y;
            }
            book
        })
        .collect();
    eprintln!("tube refutation {} squares {:?}", work.len(), stats);
    out
}
