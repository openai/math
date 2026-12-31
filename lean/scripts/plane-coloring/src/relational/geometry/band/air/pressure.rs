//! Pressure using the Board snapshots.
//!
//! For each live crown (numbered locally), index bows by 'seats'.
//! A jet has such a bow at this context and a far port (frame
//! relative to near context). Flight options for answering the
//! mark challenges likewise include far ports.
//!
//! Library (seats, moves), tiles and angle data don't depend on the
//! pair deletions. Recompute flights and sights on each round.
//! Banned jets restrict future rounds; also reuse across runs.

use super::*;

// === Library ===

/// Node index map, types
struct NodesHere {
    local: Vec<I>,
    ctx: Vec<I>,
    t: Vec<I>,
}

/// Far-port code: 1440 * node + g
type Code = u32;
fn code(node: I, g: G) -> Code {
    small(node * 1440 + g.0)
}
fn who(z: Code) -> I {
    z as I / 1440
}
fn rel(z: Code) -> G {
    G(z as I % 1440)
}
fn as_port(h: &NodesHere, z: Code) -> u64 {
    port(Port { i: h.ctx[who(z)], g: rel(z) })
}

struct Seat {
    b: Bow,
    /// candidate for some mark response
    want: bool,
    /// flight without far crown not ruled out
    cloud: bool,
    /// pressure jets with this bow (and jet in reverse)
    test: bool,
}

struct Ask {
    marks: Marks,
    seats: Vec<I>,
}

/// Per node
struct Library {
    map: HashMap<Bow, I>,
    seats: Vec<Seat>,
    asks: Vec<Ask>,

    hit: Vec<bool>,
    min_score: I,
}

impl Library {
    fn seat(&mut self, b: Bow) -> I {
        if let Some(&s) = self.map.get(&b) {
            return s;
        }
        let test = b.p.iter().filter(|&&p| self.hit[p]).count() >= self.min_score;
        let s = self.seats.len();
        self.map.insert(b, s);
        self.seats.push(Seat { b, want: false, cloud: false, test });
        s
    }

    fn new(v: &VVert, config: &Config) -> Self {
        // Select marks
        let mut narrow = vec![];
        let mut hit = vec![false; v.dot.len()];
        for (j, &m) in v.marks.iter().enumerate() {
            let ps: Vec<_> = v.a.ps.iter().copied().filter(|&p| v.dot[p] >> j & 1 != 0).collect();
            if ps.len() <= config.width && ps.iter().all(|&p| pipe(v.t, p).on()) {
                for &p in &ps {
                    hit[p] = true;
                }
                narrow.push((small(m), ps));
            }
        }
        let mut lib = Self {
            map: HashMap::new(),
            seats: vec![],
            asks: vec![],
            hit,
            min_score: 2 - config.level,
        };

        // Mark pairs. Same mark: one occurrence suffices.
        for &(m, ref xs) in &narrow {
            for &(n, ref ys) in &narrow {
                if m > n {
                    continue;
                }

                let mut seats = vec![];
                for (xs, ys) in [(xs, ys), (ys, xs)] {
                    for &p in xs {
                        for &q in ys {
                            for d in bits(v.a.gaps(p, q) as u64) {
                                if (d, p) > (neg(d), q) || m == n && d != 0 {
                                    continue;
                                }
                                seats.push(lib.seat(Bow { p: [p, q], d }));
                            }
                        }
                    }
                }
                unique(&mut seats);
                for &s in &seats {
                    lib.seats[s].want = true;
                }
                lib.asks.push(Ask { marks: [m, n], seats });
            }
        }
        lib.asks.sort_by(|a, b| a.seats.cmp(&b.seats));
        lib.asks.dedup_by(|a, b| a.seats == b.seats);
        lib
    }
}

// === Tiles ===

#[derive(Clone, Copy)]
struct End {
    node: I,
    seat: I,
    g: G, // Square → near frame
    k: G, // rotation of domain port, in K
}

/// Each pair projects to two jets.
/// 'back' is a true spot also in reverse unless step.
struct Tile {
    u: I,
    v: I,
    step: bool,
    here: Vec<Vec<End>>,
    back: Vec<Vec<End>>,
}

struct Chart {
    row: I,
    graph: paths::Graph,
    tiles: Vec<Tile>,
}

fn charts(board: &square::Board, h: &NodesHere, libs: &mut [Library], vs: &[VVert]) -> Vec<Chart> {
    let mut out = vec![];
    for (row, &(id, ref scene)) in board.rows.iter().enumerate() {
        let Some(q) = scene else {
            continue;
        };
        let s = square(id);
        let mut tiles = vec![];

        let mut ends = |u, backstep| -> Vec<Vec<End>> {
            let c = s.corner(u).g.inv();
            assert!(!q.dom[u].is_empty());
            q.dom[u]
                .iter()
                .map(|p| {
                    let node = h.local[p.i];
                    vs[p.i]
                        .sym
                        .iter()
                        .map(|&k| {
                            let f = k.mul(p.g);
                            let seat = libs[node].seat(here(s, u, f, backstep));
                            End { node, seat, g: f.mul(c), k }
                        })
                        .collect()
                })
                .collect()
        };

        for u in targets(s) {
            let v = spot(s, u).unwrap();
            let step = s.gap(u) == 0;
            if !step {
                assert!(eligible(s, v) && spot(s, v) == Some(u));
                if u > v {
                    continue;
                }
            }
            tiles.push(Tile { u, v, step, here: ends(u, false), back: ends(v, step) });
        }
        if !tiles.is_empty() {
            out.push(Chart { row, tiles, graph: paths::Graph::new(id, q) });
        }
    }
    out
}

// === Clouds (flights lacking far crown) ===

/// possible bow at corner, in frame with stabilizer g
type Class = (I, Bow); // type + bow

fn cloudy(s: &Square) -> impl Iterator<Item = I> + '_ {
    (0..4).filter(move |&u| eligible(s, u) && spot(s, u).is_none())
}

fn classes(s: &Square) -> impl Iterator<Item = Class> + '_ {
    cloudy(s).flat_map(move |u| {
        let t = s.corner(u).t;
        ty(t).sym.iter().map(move |&g| (t, here(s, u, g, false)))
    })
}

/// Want at least all squares with spots.
/// For cloud corners on snapshot squares, test domains (else
/// allow everything according to square data alone).
fn snapshot(
    q: &mut Squares,
    n: &Net,
    clock: &mut Clock,
    sharp: bool,
    h: &NodesHere,
    libs: &mut [Library],
) -> square::Board {
    let mut also = Bag::new();
    if sharp {
        for (&t, lib) in h.t.iter().zip(libs.iter()) {
            for a in &lib.seats {
                if a.want {
                    also.insert((t, a.b));
                }
            }
        }
    }
    let board = q.open(n, clock, |id| {
        let s = square(id);
        targets(s).next().is_some() || !also.is_empty() && classes(s).any(|c| also.contains(&c))
    });

    let mut done = vec![false; source().sel.len()];
    for &(id, ref scene) in &board.rows {
        done[id] = true;
        let Some(scene) = scene else {
            continue;
        };
        let s = square(id);
        for u in cloudy(s) {
            assert!(!scene.dom[u].is_empty());
            for p in &scene.dom[u] {
                let lib = &mut libs[h.local[p.i]];
                for &k in &n.nodes.vs[p.i].sym {
                    let b = here(s, u, k.mul(p.g), false);
                    if let Some(&a) = lib.map.get(&b) {
                        lib.seats[a].cloud = true;
                    }
                }
            }
        }
    }
    let mut rest = Bag::new();
    for &id in &n.sq {
        if !done[id] {
            rest.extend(classes(square(id)));
        }
    }
    for (&t, lib) in h.t.iter().zip(libs) {
        for a in &mut lib.seats {
            if rest.contains(&(t, a.b)) {
                a.cloud = true;
            }
        }
    }
    board
}

// === Jet stamp & memoization (per command) ===

struct Cache {
    /// per seat
    dead: Vec<Bag<Code>>,
    /// ordered pair of seats ↦ (distance mask, demanded)
    memo: HashMap<(I, I), (u8, bool)>,
    used: Vec<bool>, // per ask
}

fn caches(file: &AirData, h: &NodesHere, libs: &[Library]) -> Vec<Cache> {
    let mut cs: Vec<_> = libs
        .iter()
        .map(|lib| Cache {
            dead: vec![Bag::new(); lib.seats.len()],
            memo: HashMap::new(),
            used: vec![false; lib.asks.len()],
        })
        .collect();

    // Use earlier jet bans
    for run in &file.runs {
        for pass in &run.passes {
            for &(i, b, _, ref banned) in &pass.bans {
                let u = h.local[i as I];
                if u == I::MAX {
                    continue;
                }
                let Some(&s) = libs[u].map.get(&to_bow(b)) else {
                    continue;
                };
                for &x in banned {
                    let p = to_port(x);
                    let v = h.local[p.i];
                    if v != I::MAX {
                        cs[u].dead[s].insert(code(v, p.g));
                    }
                }
            }
        }
    }
    cs
}

fn flush(run: &mut Run, h: &NodesHere, libs: &[Library], cache: Vec<Cache>) {
    for ((&i, lib), c) in h.ctx.iter().zip(libs).zip(cache) {
        let number = |a: I| bin(lib.seats[a].b);
        for ((a, b), (m, used)) in c.memo {
            if used {
                run.breeze.push((small(i), number(a), number(b), m));
            }
        }
        for (ask, used) in lib.asks.iter().zip(c.used) {
            if used {
                let xs = ask.seats.iter().map(|&s| number(s)).collect();
                run.moves.push((small(i), ask.marks, xs));
            }
        }
    }
    run.breeze.sort_unstable();
}

// === Apply jet bans ===

/// Return number touched
fn apply(charts: &mut [Chart], cache: &[Cache], clock: &mut Clock, ac_only: bool) -> I {
    let rank = wave(clock);
    let hit = |a: End, b: End| {
        let dead = &cache[a.node].dead[a.seat];
        !dead.is_empty() && dead.contains(&code(b.node, b.g.mul(a.g.inv())))
    };

    let counts = par(
        charts,
        || (),
        |_, _, chart| {
            let mut change = false;
            for t in &chart.tiles {
                change |= chart.graph.restrict(rank, t.u, t.v, |i, j| {
                    for &a in &t.here[i] {
                        for &b in &t.back[j] {
                            if hit(a, b) {
                                return Some(paths::Reason {
                                    near: t.u,
                                    backstep: false,
                                    near_k: a.k,
                                    far_k: b.k,
                                });
                            }
                            if hit(b, a) {
                                return Some(paths::Reason {
                                    near: t.v,
                                    backstep: t.step,
                                    near_k: b.k,
                                    far_k: a.k,
                                });
                            }
                        }
                    }
                    None
                });
            }

            let mut c = *clock;
            if change {
                chart.graph.close(&mut c, ac_only);
            }
            (change, c)
        },
    );
    let mut n = 0;
    for (change, c) in counts {
        n += change as I;
        clock.merge(c);
    }
    n
}

// === Round data ===

#[derive(Default)]
struct Options {
    /// possible flights. Only for wanted seat without cloud.
    flights: Vec<Code>,
    /// jets for testing
    test: Vec<Code>,
}

struct Sights {
    /// dense [node][code] distance masks; fill if fewer crowns.
    /// intended for late runs.
    possible: Vec<Vec<u8>>,
}

fn gather(charts: &[Chart], libs: &[Library]) -> (Vec<Vec<Options>>, Sights) {
    let n = libs.len();
    let mut sights = Sights { possible: vec![vec![0; n * 1440]; n] };

    let mut opts: Vec<_> =
        libs.iter().map(|lib| vec_n(lib.seats.len(), |_| Options::default())).collect();
    let mut add = |a: End, b: End, face, forward| {
        let x = &libs[a.node].seats[a.seat];
        let z = code(b.node, b.g.mul(a.g.inv()));
        let o = &mut opts[a.node][a.seat];
        if x.test || libs[b.node].seats[b.seat].test {
            o.test.push(z);
        }
        if forward && x.want && !x.cloud {
            o.flights.push(z);
        }
        if face {
            sights.possible[a.node][z as I] |= wind::radius(x.b.d);
        }
    };
    for chart in charts {
        for t in &chart.tiles {
            chart.graph.pairs(t.u, t.v, |i, j| {
                for &a in &t.here[i] {
                    for &b in &t.back[j] {
                        add(a, b, !t.step, true);
                        add(b, a, !t.step, !t.step);
                    }
                }
            });
        }
    }
    (opts, sights)
}

// === Facing tips ===

/// If tips face, sight code relative to first tip's frame
fn relative(h: &NodesHere, x: Code, y: Code) -> Option<Code> {
    static TEST: OnceLock<[[Vec<bool>; 2]; 2]> = OnceLock::new();
    let t = TEST.get_or_init(|| from_fn(|a| from_fn(|b| vec_n(1440, |j| faces(b, a, G(j))))));
    let g = rel(y).mul(rel(x).inv());
    t[h.t[who(x)]][h.t[who(y)]][g.0].then_some(code(who(y), g))
}

// === Pressure ===

use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// Rank requests cheaply for both solver and proof.
fn order(lib: &Library, opt: &[Options]) -> Vec<(I, I)> {
    let mut order = vec![];
    for (j, ask) in lib.asks.iter().enumerate() {
        let mut cost = 0;
        for &s in &ask.seats {
            cost += 16;
            if !lib.seats[s].cloud {
                cost += opt[s].flights.len();
            }
        }
        order.push((cost, j));
    }
    order.sort_unstable();
    order
}

struct Local {
    tested: I,
    flight: Vec<(u32, u32, Vec<u64>)>,
    bans: Vec<(u32, u32, Marks, Vec<u64>)>,
}

fn narrow(
    h: &NodesHere,
    v: &VVert,
    lib: &Library,
    cache: &mut Cache,
    opt: &mut [Options],
    sights: &Sights,
    need: &[Vec<AtomicU8>],
) -> Local {
    let i = small(v.ctx);
    let mut used = vec![false; lib.seats.len()];
    let mut out = Local { tested: 0, flight: vec![], bans: vec![] };
    for o in opt.iter_mut() {
        unique(&mut o.flights);
        unique(&mut o.test);
        out.tested += o.test.len();
    }

    let order = order(lib, opt);
    for (a, seat) in lib.seats.iter().enumerate() {
        let mut breeze = |b: I, use_it| {
            let (m, u) = cache
                .memo
                .entry((a, b))
                .or_insert_with(|| (wind::breeze(v, seat.b, lib.seats[b].b), false));
            if use_it {
                *u = true;
            }
            *m
        };

        let mut active = std::mem::take(&mut opt[a].test);
        let mut ok = vec![];
        for &(_, j) in &order {
            if active.is_empty() {
                break;
            }
            let ask = &lib.asks[j];

            // Witness by cloud? Then no bans here.
            if ask.seats.iter().any(|&b| lib.seats[b].cloud && breeze(b, false) != 0) {
                continue;
            }
            // For each candidate with flights, set aside any witnessed jets
            for &b in &ask.seats {
                if active.is_empty() {
                    break;
                }
                let ys = &opt[b].flights;
                if ys.is_empty() {
                    continue;
                }
                let m = breeze(b, false);
                if m == 0 {
                    continue;
                }
                if m & 8 != 0 {
                    ok.append(&mut active);
                    break;
                }

                active.retain(|&x| {
                    if ys.iter().any(|&y| {
                        relative(h, x, y).is_none_or(|r| m & sights.possible[who(x)][r as I] != 0)
                    }) {
                        ok.push(x);
                        false
                    } else {
                        true
                    }
                });
            }

            if !active.is_empty() {
                // Survivors here had no witnesses. Log these bans.
                let banned = active.iter().map(|&x| as_port(h, x)).collect();
                out.bans.push((i, bin(seat.b), ask.marks, banned));
                cache.used[j] = true;
                for &b in &ask.seats {
                    let m = breeze(b, true);
                    if m == 0 {
                        continue;
                    }
                    assert!(!lib.seats[b].cloud);
                    used[b] = true;

                    for &x in &active {
                        for &y in &opt[b].flights {
                            let r = relative(h, x, y).unwrap();
                            let n = &need[who(x)][r as I];
                            if m & !n.load(Relaxed) != 0 {
                                n.fetch_or(m, Relaxed);
                            }
                        }
                    }
                }
                cache.dead[a].extend(active.drain(..));
            }
            std::mem::swap(&mut active, &mut ok);
        }
    }

    for (a, &demand) in used.iter().enumerate() {
        if demand {
            let ports = opt[a].flights.iter().map(|&x| as_port(h, x)).collect();
            out.flight.push((i, bin(lib.seats[a].b), ports));
        }
    }
    out
}

fn pressure(
    charts: &[Chart],
    h: &NodesHere,
    libs: &[Library],
    cache: &mut [Cache],
    vs: &[VVert],
    pass: &mut Pass,
) {
    let n = libs.len();
    let (opts, sights) = gather(charts, libs);
    let need = vec_n(n, |_| vec_n(n * 1440, |_| AtomicU8::new(0)));
    let mut todo: Vec<_> = opts.into_iter().zip(cache).collect();
    let logs = par(
        &mut todo,
        || (),
        |_, j, (opt, c)| narrow(h, &vs[h.ctx[j]], &libs[j], c, opt, &sights, &need),
    );
    drop(todo);

    let mut tested = 0;
    for log in logs {
        tested += log.tested;
        pass.flight.extend(log.flight);
        pass.bans.extend(log.bans);
    }
    for (j, row) in need.into_iter().enumerate() {
        for (r, b) in row.into_iter().enumerate() {
            let m = b.into_inner();
            if m != 0 {
                assert!(m < 8 && m & sights.possible[j][r] == 0);
                pass.sight.push((small(h.ctx[j]), as_port(h, small(r)), m));
            }
        }
    }

    let banned = pass.bans.iter().map(|x| x.3.len()).sum::<I>();
    let flights = pass.flight.iter().map(|x| x.2.len()).sum::<I>();
    eprintln!(
        "air s={}: {banned}/{tested} jets dead, flights {} ({flights}), sight {}",
        pass.rank,
        pass.flight.len(),
        pass.sight.len()
    );
}

// === Solver ===

pub(super) fn run(
    file: &AirData,
    q: &mut Squares,
    n: &mut Net,
    clock: &mut Clock,
    config: Config,
) -> Run {
    assert!(config.level <= 2);
    let vs = &n.nodes.vs;
    let mut h = NodesHere { local: vec![I::MAX; vs.len()], ctx: vec![], t: vec![] };
    let mut libs = vec![];
    for v in vs {
        if v.live() && v.t < T {
            h.local[v.ctx] = libs.len();
            h.ctx.push(v.ctx);
            h.t.push(v.t);
            libs.push(Library::new(v, &config));
        }
    }

    let mut board = snapshot(q, n, clock, config.sharp, &h, &mut libs);
    let mut run = Run {
        epoch: n.nodes.epoch,
        stamp: board.stamp,
        static_rank: wave(clock),
        moves: vec![],
        breeze: vec![],
        passes: vec![],
        charts: vec![],
    };
    let mut charts = charts(&board, &h, &mut libs, vs);
    let mut cache = caches(file, &h, &libs);

    // Initial pruning
    let times = par(
        &mut charts,
        || (),
        |_, _, chart| {
            let mut c = *clock;
            chart.graph.close(&mut c, config.ac_only);
            c
        },
    );
    for c in times {
        clock.merge(c);
    }
    if !file.runs.is_empty() {
        apply(&mut charts, &cache, clock, config.ac_only);
    }

    for _ in 0..config.rounds {
        let mut pass = Pass {
            input_rank: wave(clock),
            rank: wave(clock),
            flight: vec![],
            sight: vec![],
            bans: vec![],
        };
        pressure(&charts, &h, &libs, &mut cache, vs, &mut pass);
        if pass.bans.is_empty() {
            break;
        }
        run.passes.push(pass);
        if apply(&mut charts, &cache, clock, config.ac_only) == 0 {
            break;
        }
    }

    flush(&mut run, &h, &libs, cache);
    let rank = wave(clock);
    let ncharts = charts.len();
    let mut counts = [0; 4];
    for c in charts {
        let losses = c.graph.finish(rank, board.rows[c.row].1.as_mut().unwrap());
        let ns = losses.counts();
        if ns != [0; 4] {
            for i in 0..4 {
                counts[i] += ns[i];
            }
            run.charts.push(losses);
        }
    }
    eprintln!(
        "air: {ncharts} charts, losses {counts:?}, moves {}, breeze {}",
        run.moves.len(),
        run.breeze.len()
    );

    q.vote(n, clock, board);
    run
}
