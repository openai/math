//! A tiny utility to pick cuts in directed networks. Supports lazy
//! discovery of arcs, and incremental problem updates (insertion only).
//! See `Network`.
//!
//! Uses Dinic's method with terminal arcs folded into unary costs.
//! As with the other proof-search heuristics, not relied on for
//! correctness; specific to our fixed instances here.

pub const HI: usize = 0;
pub const LO: usize = 1;
pub const INF: i64 = 1 << 48;
type Ix = u32;
const NIL: Ix = Ix::MAX;

/// Variables/vertices have (small) usize names. HI=0 and LO=1 are fixed.
/// Each other EVEN vertex is "paid" if assigned high; each other ODD
/// vertex is "paid" if assigned low.
///
/// Penalties (nonnegative):
///  * `add(x,y,c)`: pay c if x high and y low
///  * `clear_with_toll(c)`: pay c per paid vertex, until reset.
///    We recommend c>0.
///
/// `solve` tries to minimize the total penalty. If the returned cost
/// is ≥INF, consider infeasible. Otherwise inspect the chosen cut
/// with `paid()` and `high(x)`. More add/solve may then follow.
///
/// Supports lazy discovery of arcs: `solve` will call a callback on
/// certain vertices, each nonterminal at most once (total between
/// resets); there one may `add` more penalties. Every paid vertex in
/// the final solution has had its call. This means you can e.g.
/// `add(x,y,c)` during the callback for x ≥2 even, as that penalty
/// applies only if x high (= paid). Or for y ≥3 odd, similarly.
#[derive(Default)]
pub struct Network {
    map: Vec<Ix>,
    vertices: Vec<Vertex>,
    edges: Vec<Edge>,
    bfs: Vec<usize>,
    paid: Vec<usize>,
    cost: i64,
    toll: i64,
}

#[derive(Clone, Copy)]
struct Vertex {
    bias: i64, // cost_high minus cost_low (residual)
    var: usize,
    first: Ix,
    current: Ix,
    dist: Ix,
    done: bool,
}

#[derive(Clone, Copy)]
struct Edge {
    c: i64,
    y: Ix,
    next: Ix,
}

impl Clone for Network {
    fn clone(&self) -> Self {
        let mut n = Self::default();
        n.clone_from(self);
        n
    }

    fn clone_from(&mut self, n: &Self) {
        self.clear();
        self.cost = n.cost;
        self.toll = n.toll;
        self.vertices.clone_from(&n.vertices);
        self.edges.clone_from(&n.edges);
        self.paid.clone_from(&n.paid);
        for (i, v) in self.vertices.iter().enumerate() {
            if v.var >= self.map.len() {
                self.map.resize(v.var + 1, NIL);
            }
            self.map[v.var] = i as Ix;
        }
    }
}

impl Network {
    pub fn clear_with_toll(&mut self, c: i64) {
        assert!((0..=INF).contains(&c));
        for v in &self.vertices {
            self.map[v.var] = NIL;
        }
        self.vertices.clear();
        self.edges.clear();
        self.paid.clear();
        self.cost = 0;
        self.toll = c;
    }

    pub fn clear(&mut self) {
        self.clear_with_toll(0);
    }

    fn vertex(&mut self, var: usize) -> usize {
        if var >= self.map.len() {
            self.map.resize(var + 1, NIL);
        }
        let i = &mut self.map[var];
        if *i == NIL {
            assert!(self.vertices.len() < NIL as usize);
            *i = self.vertices.len() as Ix;
            let bias = if var & 1 == 0 { self.toll } else { -self.toll };
            self.vertices.push(Vertex {
                var,
                bias,
                first: NIL,
                current: NIL,
                dist: NIL,
                done: false,
            });
        }
        *i as usize
    }

    pub fn high(&self, var: usize) -> bool {
        let i = *self.map.get(var).unwrap_or(&NIL);
        if i < NIL {
            return self.vertices[i as usize].dist < NIL;
        }
        if var < 2 {
            return var == HI;
        }
        var & 1 == 1
    }

    /// Add penalty c for assigning x high, y low.
    pub fn add(&mut self, x: usize, y: usize, c: i64) {
        if c == 0 || x == y || x == LO || y == HI || self.cost >= INF {
            return;
        }
        assert!(c > 0);
        let c = c.min(INF);
        if y == LO && x == HI {
            self.cost += c;
        } else if y == LO {
            let i = self.vertex(x);
            let b = &mut self.vertices[i].bias;
            self.cost += (-*b).max(0).min(c);
            *b = (*b + c).min(INF);
        } else if x == HI {
            let i = self.vertex(y);
            let b = &mut self.vertices[i].bias;
            self.cost += (*b).max(0).min(c);
            *b = (*b - c).max(-INF);
        } else {
            let x = self.vertex(x);
            let y = self.vertex(y);
            assert!(self.edges.len() + 1 < NIL as usize);
            for (a, b, c) in [(x, y, c), (y, x, 0)] {
                let next = std::mem::replace(&mut self.vertices[a].first, self.edges.len() as Ix);
                self.edges.push(Edge { y: b as Ix, c, next });
            }
        }
    }

    // Augment DFS in layered graph of shortest residual paths.
    fn augment(&mut self, x: usize, len: Ix, limit: i64) -> i64 {
        let d = self.vertices[x].dist;
        if d == len {
            let f = self.vertices[x].bias.min(limit);
            self.vertices[x].bias -= f;
            return f;
        }
        let mut sum = 0;
        while self.vertices[x].current != NIL {
            let i = self.vertices[x].current as usize;
            let Edge { c, y, next } = self.edges[i];
            if c > 0 && self.vertices[y as usize].dist == d + 1 {
                let f = self.augment(y as usize, len, c.min(limit - sum));
                self.edges[i].c -= f;
                self.edges[i ^ 1].c += f;
                sum += f;
                if sum == limit {
                    break;
                }
            }
            self.vertices[x].current = next;
        }
        sum
    }

    fn phase(&mut self) -> bool {
        self.bfs.clear();
        for (x, v) in self.vertices.iter_mut().enumerate() {
            v.dist = NIL;
            if v.bias < 0 {
                self.bfs.push(x);
                v.dist = 0;
            }
        }
        let sources = self.bfs.len();
        let mut len = NIL;
        let mut j = 0;
        while j < self.bfs.len() {
            let x = self.bfs[j];
            let d = self.vertices[x].dist;
            if d == len {
                break;
            }
            j += 1;
            let mut e = self.vertices[x].first;
            self.vertices[x].current = e;
            while e != NIL {
                let Edge { c, y, next } = self.edges[e as usize];
                if c > 0 {
                    let v = &mut self.vertices[y as usize];
                    if v.dist == NIL {
                        v.dist = d + 1;
                        if v.bias > 0 {
                            len = v.dist;
                        }
                        self.bfs.push(y as usize);
                    }
                }
                e = next;
            }
        }
        if len == NIL {
            return false;
        }
        let old = self.cost;
        for i in 0..sources {
            let x = self.bfs[i];
            let f = self.augment(x, len, -self.vertices[x].bias);
            self.vertices[x].bias += f;
            self.cost += f;
            if self.cost >= INF {
                return true;
            }
        }
        assert!(old < self.cost);
        true
    }

    pub fn solve(&mut self, mut lazy: impl FnMut(&mut Self, usize)) -> i64 {
        while self.cost < INF {
            if self.phase() {
                continue;
            }
            self.paid.clear();
            let mut clean = true;
            for i in 0..self.vertices.len() {
                let v = &mut self.vertices[i];
                let x = v.var;
                if (v.dist < NIL) == (x & 1 == 0) {
                    self.paid.push(x);
                    if !v.done {
                        v.done = true;
                        lazy(self, x);
                        clean = false;
                    }
                }
            }
            if clean {
                break;
            }
        }
        self.cost
    }
}
