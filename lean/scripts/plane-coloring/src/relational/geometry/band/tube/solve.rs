//! Forward orchestration and archive.

use super::*;

pub struct Job {
    pub data: Data,
    pub full: bool,
    pub losses: beams::Losses,
}
dump_impl!(Job, data, full, losses);

pub struct Phase {
    pub snap: Snap,
    pub ac: u8,
    pub jobs: Vec<Job>,
    /// Last reserved stamp before square vote
    pub pre: Stamp,
    /// Additional stamps after vote
    pub post: Stamp,
    pub heard: Vec<Vec<hearing::Loss>>,
}
dump_impl!(Phase, snap, ac, jobs, pre, post, heard);

#[derive(Default)]
pub struct TubeData {
    pub phases: Vec<Phase>,
}
dump_impl!(TubeData, phases);

fn arg<'a>(args: &[&'a str], i: I, default: &'a str) -> &'a str {
    args.get(i).copied().filter(|s| !s.is_empty()).unwrap_or(default)
}

fn select(n: &Net, id: I, region: &str) -> bool {
    let s = square::square(id);
    let mut bars = 0;
    s.bars(|_, _| bars += 1);
    if bars != 4 {
        return false;
    }

    let paying = || s.c.iter().any(|c| c.is_some_and(payspair));
    let yes = match region {
        "pay" => paying(),
        "tt" => bright(s),
        "other" => paying() && !bright(s),
        "all" => true,
        x => x.parse::<I>().unwrap() == id,
    };
    yes && square::solve::incidences(id).iter().all(|a| {
        let l = &n.ls[a.id];
        l.ids.binary_search(&a.ray).ok().is_none_or(|x| {
            l.join.as_ref().is_some_and(|j| j.want.as_ref().is_none_or(|m| m.get(x)))
        })
    })
}

impl Sidecar for TubeData {
    fn step(
        &mut self,
        q: &mut square::Squares,
        n: &mut Net,
        clock: &mut Clock,
        args: &[&str],
    ) -> bool {
        if args[0] != "tube" {
            return false;
        }
        let mode = arg(args, 1, "p");
        let pin = mode.strip_prefix('+');
        let (beam, ac) = match pin.unwrap_or(mode) {
            "p" => (false, 0),
            "b" | "d" => (true, 0),
            "n" => (true, 2),
            "c" => (true, 3),
            x => panic!("bad tube mode {x}"),
        };
        let region = arg(args, 2, "pay");
        let cap = arg(args, 3, "100000").parse::<I>().unwrap();
        let hearing = beam && arg(args, 4, "1") != "0";
        assert!(args.len() <= 5);
        let diagonal = pin.unwrap_or(mode) == "d";
        let cfg = beams::Limits { diagonal, beam, ac, hearing, cap };
        self.phases.push(phase(q, n, clock, cfg, region, pin.is_some()));
        true
    }

    fn save(&self, _n: &Net, dir: &Path) {
        self.write_dump(dir.join("tube"));
    }
}

fn phase(
    q: &mut square::Squares,
    n: &mut Net,
    clock: &mut Clock,
    cfg: beams::Limits,
    region: &str,
    pin: bool,
) -> Phase {
    // Solve selected jobs independently
    let mut board = q.open(n, clock, |id| select(n, id, region));
    let mut snap = Snap::new(n, &board);
    let inbox: Vec<_> = n.ls.iter().map(|_| hearing::Inbox::default()).collect();

    let mut full = vec![false; source().sel.len()];
    let mut work = vec![];
    for (id, scene) in &mut board.rows {
        if let Some(scene) = scene {
            let d = snap.capture(n, *id, scene, cfg.ac != 0, pin);
            work.push((d, scene));
        } else {
            full[*id] = true;
        }
    }

    let results = par(
        &mut work,
        || (),
        |_, _, (d, scene)| {
            let g = Grid::new(&snap, d);
            let mut stats = Stats::default();
            let votes = beams::Votes::solve(&g, &mut stats, cfg);
            let losses = votes.apply(d, scene, &mut stats);
            if cfg.hearing {
                hearing::send(&inbox, &g, &votes);
            }
            (votes.full, losses, stats)
        },
    );
    let mut stats = Stats::default();
    let jobs = work
        .into_iter()
        .zip(results)
        .map(|((data, _), (b, losses, s))| {
            for (x, y) in stats.0.iter_mut().zip(s.0) {
                *x += y;
            }
            full[data.sq] = b;
            Job { data, full: b, losses }
        })
        .collect();

    clock.reserve(256 + 8 * AC_LIMIT);
    let pre = clock.tick();
    let skip = if cfg.hearing { hearing::skip(n, &full) } else { vec![] };

    q.vote(n, clock, board);

    let heard = if cfg.hearing {
        let mut work: Vec<_> = n.ls.iter_mut().zip(inbox).collect();
        let vs = &n.nodes.vs;
        par(&mut work, || (), |_, i, (l, v)| hearing::apply(vs, l, std::mem::take(v), &skip[i]))
    } else {
        vec![]
    };
    clock.reserve(200);
    let post = clock.tick();

    for l in heard.iter().flatten() {
        for b in &l.batches {
            stats.inc(15, b.ban.len());
        }
    }
    println!("tube {:?}", stats.0);
    Phase { snap, ac: cfg.ac, jobs, pre, post, heard }
}

impl BandComponent for TubeData {
    fn load(dir: &Path) -> Self {
        let p = dir.join("tube");
        if p.exists() { Self::read_dump(p) } else { Self::default() }
    }

    fn register<'a>(
        &'a self,
        k: &'a BandData,
        i: &'a crate::relational_rules::Instance,
        r: &mut Register<'a>,
    ) {
        if self.phases.is_empty() {
            return;
        }
        let keys = Keys::new(self);
        let cover = raw::register(self, k, i, r, keys);
        inner::register(self, k, i, r, keys, cover);
        outer::register(self, k, i, r, keys);
    }
}
