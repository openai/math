use super::*;

mod angular;
mod arc;
mod node;
mod rows;
mod vote;

/// Solver link key, endpoints in canonical port order.
#[derive(Clone, Copy)]
struct L {
    sp: I,
    p: [Port; 2],
    want: bool,
}

impl L {
    fn root(sp: I) -> Self {
        Self { sp, p: book().sp[sp].map(|z| Port { i: z.t, g: ID }), want: false }
    }
    fn half(sp: I, r: I, p: Port) -> Self {
        let mut x = Self::root(sp);
        x.p[r] = p;
        x
    }

    fn pack(self) -> u128 {
        let [a, b] = self.p.map(|h| (h.i as u128) | (h.g.0 as u128) << 24);
        self.sp as u128 | a << 7 | b << 42 | (self.want as u128) << 77
    }

    fn unpack(n: u128) -> Self {
        let port = |h: u128| Port { i: h as I & ((1 << 24) - 1), g: G((h >> 24) as I & 2047) };
        Self { sp: n as I & 127, p: [port(n >> 7), port(n >> 42)], want: (n >> 77) & 1 != 0 }
    }
}

/// Demand code in the solver logs. Gap bucket 0-11, exit (-/+
/// respectively) 12-13, wanted 14. 16+ marks.
type Need = u32;
const WANT: Need = 14;
fn mark(r: I, m: I) -> Need {
    16 + r as u32 + 2 * small(m)
}

#[derive(Default)]
struct Tape {
    // Link keys packed.
    // (link, stamp, need) Has deaths
    drop: Vec<(u128, u32, Need)>,
    // Vote records. (link, stamp, epoch, side to extend, want, ys).
    front: Vec<(u128, u32, u32, u8, bool, Vec<u32>)>,
    arc: Vec<(u128, u32, Vec<(u32, Need)>)>,
}

dump_impl!(Tape, drop, front, arc);

/// Node dyad (or symbol with zero gap) at one stamp. Local pipes.
type NodeLogs = Vec<(u32, u32, Vec<(u16, u16, u8)>)>;

type Both<'a> = (&'a mut LaneX, &'a mut Tape);

#[derive(Default)]
pub struct EdgeData {
    frontier: Vec<(Stamp, Vec<[Vec<Port>; 2]>)>,
    /// atlas wants.
    wants: Vec<u16>,
    play: NodeLogs,
    tape: Vec<Tape>,
    pin: Vec<angular::Batch>,
    root: root::Logs,
}
pub mod root;

struct Solver {
    net: Net,
    /// rough pair tables holding on each type without context
    roots: [Dyads; 4],
    log: EdgeData,
    clock: Clock,
    sq: SquareData,
}
dump_impl!(Solver, net, roots, log, clock, sq);

impl Solver {
    fn new() -> Self {
        let src = source();
        let nodes = Nodes::new(src, catalog());
        let cos = nodes.vs.iter().map(|v| Coset::new(v.t, &v.sym)).collect();
        let mut log = EdgeData::default();
        let mut ls = vec![];
        for (id, rays) in src.rays().into_iter().enumerate() {
            let lo = log.wants.len();
            let hi = lo + rays.len();
            log.wants.resize(hi, 0);
            log.tape.push(Tape::default());
            let mut y = Bits::new(rays.len());
            for i in 0..rays.len() {
                y.add(i);
            }
            let half = L::root(id).p.map(|p| vec![(p, y.clone())]);
            ls.push(LaneX { id, rays, ids: (lo..hi).collect(), half, rel: None, join: None });
        }
        let roots = from_fn(|t| nodes.vs[t].a.clone());
        let sq = (0..src.sel.len()).collect();
        let net = Net { nodes, cos, ls, sq };
        let mut s = Solver { net, roots, log, clock: Clock::default(), sq: SquareData::default() };
        s.frontier();
        s.hear();
        s
    }

    fn frontier(&mut self) {
        assert_eq!(self.log.frontier.len(), self.net.nodes.epoch);
        self.log.frontier.push((
            self.clock.tick(),
            self.net
                .ls
                .iter()
                .map(|l| from_fn(|r| l.half[r].iter().map(|x| x.0).collect()))
                .collect(),
        ));
    }

    fn save(&self, path: &str) {
        let dir = Path::new(path);
        std::fs::create_dir_all(dir).unwrap();
        self.log.write_dump(dir.join("edge"));
        self.net.nodes.save(dir);
        self.sq.save(&self.net, dir);
    }

    fn step(&mut self, args: &[&str], cache: &mut sat::Cache) {
        match args {
            ["saturate"] => self.saturate(cache, 30),
            ["saturate", n] => self.saturate(cache, n.parse().unwrap()),
            ["reset-saturation"] => *cache = sat::Cache::default(),
            ["node-mode", spec] => Nodes::control(spec),
            ["propagate"] => {
                self.play();
                self.listen();
            }
            ["parallel-angles", args @ ..] => self.volley(args),
            ["split", ts] => self.split(ts),
            ["propagate-root"] => self.root_play(),
            // Refresh the Station whitelist (same contexts, later stamp).
            ["next-epoch"] => {
                self.net.nodes.epoch += 1;
                self.frontier();
            }
            ["arc-consistency", args @ ..] => self.arc(args),
            ["join", args @ ..] => self.join(args),
            // Replace selected pay joins by full joins. The new rows may
            // be coarser even on wanted rays; earlier votes still apply.
            ["widen-join", lanes, limit] => {
                assert!(!lanes.contains(['w', 'j']));
                for l in &mut self.net.ls {
                    if selected(l, lanes) && selected(l, "w") {
                        l.join = None;
                    }
                }
                self.join(&[lanes, "", limit]);
                assert!(self.net.ls.iter().all(|l| !selected(l, lanes) || l.join.is_some()));
            }
            ["angles", args @ ..] => self.angular(args),
            ["pin-root", args @ ..] => self.root_pin(args),
            ["star"] => self.star(),
            ["intersect-supports", args @ ..] => self.both(args),
            _ => {
                assert!(self.sq.step(&mut self.net, &mut self.clock, args), "unknown {args:?}");
                self.tidy();
            }
        }
        assert!(self.net.nodes.vs.len() < 1 << 24);
    }
}

/// Lane selector. Default all lanes. Conditions joined by / (and):
/// 'c' crown-crown, 'j' joined, 'w' want join,
/// numbers or ranges; alternatives separated by + (or). Negate with -.
fn selected(l: &LaneX, expr: &str) -> bool {
    if expr.is_empty() {
        return true;
    }
    expr.split('/').all(|term| {
        let x = term.trim_start_matches('-');
        let matched = x.split('+').any(|s| match s {
            "c" => l.sp().iter().all(|z| z.t < T),
            "j" => l.join.is_some(),
            "w" => l.join.as_ref().is_some_and(|j| j.want.is_some()),
            _ => {
                let (a, b) = s.split_once('-').unwrap_or((s, s));
                a.parse::<I>().unwrap() <= l.id && l.id <= b.parse::<I>().unwrap()
            }
        });
        matched ^ (term != x)
    })
}

/// Replay support eliminations in the order specified by the band schedule.
pub fn solve_main(args: &[String]) {
    let [schedule, out] = args else { panic!("expected schedule and support directory") };
    let mut cache = sat::Cache::default();
    let mut solver = Solver::new();
    for command in schedule.split_whitespace() {
        solver.step(&command.split(':').collect::<Vec<_>>(), &mut cache);
    }
    solver.save(out);
    assert!(payoff::try_win(&solver.net, Path::new(out)));
}

mod leases;
mod register;
pub mod rlist;
mod sat;
pub use leases::ports;

fn rays() -> &'static [Ray] {
    static CACHE: OnceLock<Vec<Ray>> = OnceLock::new();
    CACHE.get_or_init(|| source().rays().into_iter().flatten().collect())
}
mod disjoint;
mod joint_reachability;
mod support_intersection;
