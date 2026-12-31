//! Volleys of Joint reachability cuts interleaved with AC propagation.
//!
//! After several rounds of local propagation, retain only the steps used to exclude the target
//! row.

use super::*;
use fire::{Fireball, Step};
use rows::Work;
mod columns;

#[derive(Clone, Copy)]
struct Options {
    rounds: I,
    k: Option<I>, // demand small dying dyads; None: demand all losses
    rate: I,      // if >0, skip non-death jobs costing more than this per dyad
}

/// Return number of demanded groups.
fn target(i: &Input, half: Option<I>, k: Option<I>, live: &[bool], demanded: &mut [bool]) -> I {
    if k == Some(0) {
        return 0;
    }
    if let (Some(r), Some(k)) = (half, k) {
        assert!(k < I::MAX / 2);
        let key = |x: I| i.p[r][x] * 12 + i.ray[x].d;
        let mut count = vec![0usize; ty(book().sp[i.k.sp][r].t).p.len() * 12];
        for x in 0..live.len() {
            let v = &mut count[key(x)];
            *v = if live[x] { k + 1 } else { *v + 1 };
        }
        for x in 0..live.len() {
            demanded[x] = count[key(x)] <= k;
        }
        count.into_iter().filter(|&n| n != 0 && n <= k).count()
    } else {
        for (d, &l) in demanded.iter_mut().zip(live) {
            *d = !l;
        }
        demanded.iter().filter(|&&d| d).count()
    }
}

struct Field {
    cache: columns::Cache,
    grid: angle_support::Grid,
    blocker: angle_support::Blocker,
}

use std::time::Instant;

#[derive(Default, Debug)]
struct Stats {
    raw: I,
    dead: I,
    groups: I,
    kept: I,
    refused: I,
    // timings in microseconds (advisory)
    column: I,
    passes: I,
    ac: I,
    retro: I,
    blocks: I,
}
impl Stats {
    fn add(&mut self, s: Self) {
        self.raw += s.raw;
        self.dead += s.dead;
        self.groups += s.groups;
        self.kept += s.kept;
        self.refused += s.refused;
        self.column += s.column;
        self.passes += s.passes;
        self.ac += s.ac;
        self.retro += s.retro;
        self.blocks += s.blocks;
    }
}
fn micros(t: Instant) -> I {
    t.elapsed().as_micros() as I
}

impl Field {
    fn new(w: &Work) -> Self {
        let t = book().sp[w.k.sp].map(|e| e.t);
        let rel = w.rel.expect("volley needs root relation");
        Self {
            cache: columns::Cache::default(),
            grid: angle_support::Grid::new(t, w.rays, rel),
            blocker: angle_support::Blocker::new(t, w.rays, rel),
        }
    }

    fn salvo(
        &self,
        w: &mut Work,
        i: &Input,
        opt: Options,
        s: &mut Stats,
        volley: Volley,
    ) -> Vec<Log> {
        let t = Instant::now();
        let cols = self.cache.columns(w, i);
        s.column += micros(t);

        let t = Instant::now();
        let mut fire = Fireball::new(i, &cols);
        fire.stage(&[]);
        s.ac += micros(t);
        let mut stages = 1;
        let dead = loop {
            if !fire.live().contains(&true) {
                break true;
            }
            if stages > opt.rounds {
                break false;
            }
            let t = Instant::now();
            let losses = self.grid.losses(&i.ix, &cols, fire.live());
            s.passes += micros(t);
            if losses.is_empty() {
                break false;
            }
            s.raw += losses.len();
            let t = Instant::now();
            fire.stage(&losses);
            s.ac += micros(t);
            stages += 1;
        };

        let mut demanded = vec![false; i.ix.len()];
        let cap = if dead {
            s.dead += 1;
            I::MAX
        } else {
            let groups = match volley {
                Volley::First(m) => {
                    if let Some(m) = m {
                        for x in 0..demanded.len() {
                            if fire.live()[x] {
                                m.add(i.ix[x]);
                            }
                        }
                    }
                    target(i, w.half, opt.k, fire.live(), &mut demanded)
                }
                Volley::Again(m) => {
                    let r = w.half.unwrap();
                    for x in 0..demanded.len() {
                        demanded[x] = !fire.live()[x] && m[w.ids[i.ix[x]]][r];
                    }
                    demanded.iter().filter(|&&d| d).count()
                }
            };
            if groups == 0 {
                return vec![];
            }
            s.groups += groups;
            if opt.rate == 0 { I::MAX } else { groups.saturating_mul(opt.rate) }
        };

        let mut kept = 0;
        let mut steps = vec![];
        for stage in (0..stages).rev() {
            let t = Instant::now();
            let kill = steps.is_empty() && dead;
            let step = fire.retro_stage(&mut demanded, kill);
            s.retro += micros(t);
            assert_eq!(kill, step.death.is_some());
            kept += step.seeds.len();
            if kept > cap {
                s.refused += 1;
                return vec![];
            }
            let t = Instant::now();
            if stage == 1 {
                // Free (AC-only) blockers from stage 0.
                for (d, &l) in demanded.iter_mut().zip(fire.live()) {
                    *d = !l;
                }
            } else {
                self.blocker.demand(&i.ix, &cols, fire.live(), &step.seeds, &mut demanded);
            }
            s.blocks += micros(t);
            steps.push(step);
        }
        s.kept += kept;
        steps.into_iter().rev().map(|step| Log::apply(w, i, step)).collect()
    }
}

enum Volley<'a> {
    First(Option<&'a mut Bits>),
    Again(&'a [[bool; 2]]),
}

struct Log {
    k: L,
    joint_reachability: Option<Record>,
    levels: Vec<Vec<(u32, Need)>>,
    death: Option<Need>,
}

impl Log {
    fn apply(w: &mut Work, i: &Input, step: Step) -> Self {
        let input = (!step.seeds.is_empty()).then(|| w.row.clone());
        let mut take = |x: I| {
            let y = i.ix[x];
            assert!(w.row.get(y));
            w.row.del(y);
            small(w.ids[y])
        };
        let k = w.k;
        let joint_reachability = input.map(|input| Record {
            k: k.pack(),
            input,
            losses: Some(step.seeds.into_iter().map(&mut take).collect()),
        });
        let levels = step
            .levels
            .into_iter()
            .map(|level| level.into_iter().map(|(x, q)| (take(x), q)).collect())
            .collect();
        if step.death.is_some() {
            w.row.clear();
        }
        Self { k, joint_reachability, levels, death: step.death }
    }
}

/// Skip half jobs not used by the chosen play orientation.
fn feeds(w: &Work, vs: &[VVert]) -> bool {
    let Some(r) = w.half else {
        return true;
    };
    let port = w.k.p[r];
    let v = &vs[port.i];
    v.sym.iter().any(|k| {
        let g = k.mul(port.g);
        let p = g.p(v.t, book().sp[w.k.sp][r].p);
        node::ori(v.t)[p].1 == (r, g)
    })
}

impl Solver {
    /// volley:selection:rounds:k:layers:rate (trailing layers and rate optional)
    /// selection lanes as usual (^ prefix: feeding jobs only), or * for spot
    /// Append `r<cost>` to `k` for a second pass seeking global ray losses.
    pub(in super::super) fn volley(&mut self, args: &[&str]) {
        let (k, cost) =
            args[2].split_once('r').map_or((args[2], 0), |(k, c)| (k, c.parse::<I>().unwrap()));
        let opt = Options {
            rounds: args[1].parse().unwrap(),
            k: (!k.is_empty()).then(|| k.parse().unwrap()),
            rate: args.get(4).map_or(0, |x| x.parse().unwrap()),
        };
        let layers = args.get(3).copied().unwrap_or("");
        let feed = args[0].strip_prefix('^');
        let sel = feed.unwrap_or(args[0]);
        let dynamic = sel.strip_prefix('*');

        let vs = &self.net.nodes.vs;
        let mut js = jobs(&mut self.net.ls, if dynamic.is_none() { sel } else { "" }, layers);
        if feed.is_some() {
            js.retain(|w| feeds(w, vs));
        }
        if let Some(d) = dynamic {
            spot(&mut js, vs, d.parse().unwrap_or(1));
        }
        let fields: Vec<_> = (0..book().sp.len()).map(|_| OnceLock::new()).collect();

        let pass = |js: &mut [Work], opt: Options, targets: Option<&[[bool; 2]]>| {
            let runs = par(
                js,
                || (),
                |_, _, w| {
                    let field = fields[w.k.sp].get_or_init(|| Field::new(w));
                    let i = w.input(vs, &self.roots);
                    let mut s = Stats::default();
                    let mut live = (cost > 0 && targets.is_none()).then(|| Bits::new(w.ids.len()));
                    let volley = targets.map_or(Volley::First(live.as_mut()), Volley::Again);
                    (field.salvo(w, &i, opt, &mut s, volley), s, live)
                },
            );
            let mut total = Stats::default();
            let mut batches = vec![];
            let mut lives = vec![];
            for (logs, s, l) in runs {
                lives.extend(l);
                total.add(s);
                for (j, l) in logs.into_iter().enumerate() {
                    if j == batches.len() {
                        batches.push(vec![]);
                    }
                    batches[j].push(l);
                }
            }
            println!("volley {} jobs {total:?}", js.len());
            (batches, lives)
        };

        let (mut batches, lives) = pass(&mut js, opt, None);
        if cost > 0 {
            // Look for a ray over one side with few jobs containing
            // it and none retaining it under full local volleys.
            assert!(cost < I::MAX);
            let mut counts = vec![[0usize; 2]; self.log.wants.len()];
            for (w, live) in js.iter().zip(&lives) {
                if let Some(r) = w.half {
                    for x in w.row.iter() {
                        let c = &mut counts[w.ids[x]][r];
                        *c = if live.get(x) { I::MAX } else { c.saturating_add(1) };
                    }
                }
            }
            let targets: Vec<_> = counts
                .iter()
                .map(|&[a, b]| {
                    [
                        a > 0 && a <= cost && (b == 0 || a <= b),
                        b > 0 && b <= cost && (a == 0 || b < a),
                    ]
                })
                .collect();
            println!(
                "second pass on {} rays",
                targets.iter().filter(|t| t.contains(&true)).count()
            );
            js.retain(|w| w.half.is_some_and(|r| w.row.iter().any(|x| targets[w.ids[x]][r])));
            batches.extend(pass(&mut js, Options { rate: 0, ..opt }, Some(&targets)).0);
        }
        for batch in batches {
            let h = batch.iter().map(|l| l.levels.len()).max().unwrap();
            let stamp = self.clock.reserve(2 + h);
            let mut records = vec![];
            for Log { k, joint_reachability, levels, death } in batch {
                records.extend(joint_reachability);
                let t = &mut self.log.tape[k.sp];
                for (j, l) in levels.into_iter().enumerate() {
                    if !l.is_empty() {
                        t.arc.push((k.pack(), small(stamp + 1 + j), l));
                    }
                }
                if let Some(q) = death {
                    t.drop.push((k.pack(), small(stamp + 1 + h), q));
                }
            }
            if !records.is_empty() {
                self.archive(stamp, 1, 4, records);
            }
        }
        self.tidy();
    }
}
