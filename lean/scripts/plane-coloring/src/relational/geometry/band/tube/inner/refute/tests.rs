//! Ticket registry and unary masks.
//!
//! Cell: zone prescribed.
//! Mark: hit marker via corner and frame.
//! Window: zone projects on axis to gap; two prescribed pipes.
//! Exit: given side, shot at opposite side has specified cells
//! and letters. Plus it exits: case zero = zone not open;
//! case i+1 = zone open and letters at sides differ at corner i.

use super::*;

fn gap_of(code: u8, axis: u8) -> u8 {
    code >> (4 * axis) & 15
}

fn cells(code: u8, side: u8) -> u8 {
    let slot = |d: u8| if side == 1 || d % 2 == 1 { d / 2 } else { (d / 2 + 5) % 6 };
    slot(code & 15) | slot(code >> 4) << 3
}

impl Ticket {
    fn zone(self, code: u8) -> bool {
        match self {
            Self::Cell(z) => z == code,
            Self::Mark { .. } => true,
            Self::Window { axis, gap, .. } => gap_of(code, axis) == gap,
            Self::Exit { side, cells: c, case, .. } => {
                cells(code, 1 - side) == c && (code & 17 == 17) == (case != 0)
            }
        }
    }
}

#[derive(Default)]
pub struct Pool {
    ids: HashMap<Ticket, u32>,
    pub list: Vec<Ticket>,
}

impl Pool {
    fn add(
        &mut self,
        s: &mut Solver,
        c: &Catalog,
        t: Ticket,
        corners: &[u8],
        pass: impl Fn(u8, I) -> bool,
    ) -> u32 {
        if let Some(&id) = self.ids.get(&t) {
            return id;
        }
        let id = small(self.list.len());
        assert!(id < ANY_T);
        self.list.push(t);
        self.ids.insert(t, id);

        let k = Cube { t: id, ..BLANK };
        let mut valid: Mask = 0;
        // First zone mask (may combine with invalid pipe masks).
        for (z, &code) in c.zones.iter().enumerate() {
            if t.zone(code as u8) {
                valid |= 1 << z;
            }
        }
        if valid.count_ones() as I != c.zones.len() {
            s.leaf(Clause { cube: k, pivot: Z, mask: !valid }, Leaf::Ticket);
        }

        for (z, ps) in c.pipes.iter().enumerate() {
            if valid >> z & 1 == 0 {
                continue;
            }
            let mut cube = k;
            cube.a[Z] = z as u8;
            for &u in corners {
                let mut good: Mask = 0;
                for (j, &a) in ps[u as I].iter().enumerate() {
                    if pass(u, a) {
                        good |= 1 << j;
                    }
                }
                if good.count_ones() as I == ps[u as I].len() {
                    continue;
                }
                s.leaf(Clause { cube, pivot: Q + u as I, mask: !good }, Leaf::Ticket);
                if good == 0 {
                    break;
                }
            }
        }
        id
    }

    pub fn need(&mut self, s: &mut Solver, v: &View, b: &Base, n: Need) -> u32 {
        match n {
            Need::Cell(z) => {
                self.add(s, v.cat, Ticket::Cell(v.cat.zones[z] as u8), &[], |_, _| false)
            }
            Need::Mark(u, j) => {
                let p = v.g.d.dom[u][b[u].unwrap()];
                let a = &v.g.s.vertices[&p.i];
                let t = Ticket::Mark { u: u as u8, g: short(p.g.0), m: small(a.marks[j]) };
                self.add(s, v.cat, t, &[u as u8], |_, q| a.dot[p.g.p(a.t, q & 1023)] >> j & 1 != 0)
            }
        }
    }

    pub fn window(&mut self, s: &mut Solver, v: &View, (h, y): (I, I)) -> u32 {
        let a = &v.g.d.arcs()[h];
        let axis = v.g.d.rows[h].i % 2;
        let ray = v.g.s.lanes[&a.id].rays[y];
        let d = a.g[0].inv().gap(ray.d);
        let gap = if a.u[0] >> axis & 1 != 0 { opp(d) } else { d };
        let order = if a.u[0] < a.u[1] { [0, 1] } else { [1, 0] };
        let corners = order.map(|j| a.u[j] as u8);
        let qs = order.map(|j| {
            let t = v.g.w.sq.corner(a.u[j]).t;
            short(q(t, a.g[j].inv().p(t, ray.q[j])))
        });
        let t = Ticket::Window { axis: axis as u8, gap: gap as u8, corners, q: qs };
        self.add(s, v.cat, t, &corners, |u, x| qs[(u == corners[1]) as I] as I == x)
    }

    pub fn exit(
        &mut self,
        s: &mut Solver,
        v: &View,
        x: &Shot,
        side: I,
        key: arc_consistency::Key,
    ) -> u32 {
        let cells = cells(v.cat.zones[x.z as I] as u8, side as u8);
        let letters = from_fn(|u| ((key >> (6 * u)) & 63) as u8);
        let ids: [u32; 5] = from_fn(|i| {
            let t = Ticket::Exit { side: side as u8, cells, letters, case: i as u8 };
            self.add(s, v.cat, t, &[0, 1, 2, 3], |u, q| {
                let p = pipe(q >> 10, q & 1023);
                [p.l, p.r][1 - side] == letters[u as I] as I && (i != u as I + 1 || p.l != p.r)
            })
        });
        assert_eq!(ids, from_fn(|i| ids[0] + i as u32));
        ids[0]
    }
}
