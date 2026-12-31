//! Coding of actual resolution fields.

use super::*;

pub const HINT: I = 13;
pub const TAG: I = 24;
pub const TICKET: I = 2 + 8 + 2 + 11 + 24 + 1 + 4 + 2 + 24 + 1 + 6 + 24 + 3;
pub const PAYLOAD: I = SCENE + SHOT + 4 + SHOT + TICKET + 4 * HINT + TAG;

pub fn idx(i: I) -> Tm {
    Tm::nat(2, i)
}

/// A checked hint `code` against actual value. When they don't agree
/// we send all-ones as field value to the resolution certificate.
/// Thus, by design, matching a concrete literal (not wildcard)
/// automatically justifies use of the decoder.
#[derive(Clone, Copy)]
pub struct Cipher {
    pub hint: Tm,
    pub check: Tm,
}
impl Cipher {
    fn new(hint: Tm, decoded: Tm, value: Tm) -> Self {
        Self { hint, check: value.eqb(decoded) }
    }
    pub fn safe(self) -> Tm {
        self.check.mux(self.hint, Tm::ones(self.hint.w()))
    }
}

#[derive(Clone, Copy)]
pub struct Alphabet {
    /// Inverse hint map indexes by low bits.
    low: I,
    hint: Table,
    val: Table,
    pub length: Table,
}

impl Alphabet {
    pub fn value(self, a: Tm, code: Tm) -> Tm {
        self.val.row(a.app(code))
    }

    pub fn cipher(self, a: Tm, x: Tm) -> Cipher {
        let h = self.hint.row(a.app(x.resize(self.low)));
        Cipher::new(h, self.value(a, h), x)
    }

    pub fn valid(self, a: Tm, x: Tm) -> Tm {
        let c = self.cipher(a, x);
        c.check.and(c.hint.ult(self.length.row(a)))
    }

    fn build(low: I, w: I, dicts: Vec<Vec<I>>) -> Self {
        let mut hint = vec![127; dicts.len() << low];
        let mut val = vec![0; dicts.len() << 7];
        for (a, vs) in dicts.iter().enumerate() {
            for (k, &x) in vs.iter().enumerate() {
                val[(a << 7) + k] = x;
                hint[(a << low) + x % (1 << low)] = k;
            }
        }
        Self {
            low,
            hint: list(7, &hint),
            val: list(w, &val),
            length: tab(dicts.len(), 7, |i| dicts[i].len()),
        }
    }
}

#[derive(Clone, Copy)]
pub struct Labels {
    /// Book index by square ID
    pub book: Table,
    /// Zone alphabet by book
    pub za: Alphabet,
    /// Pipe alphabets
    pub qa: Alphabet,
    by: Table,
    ports: Table,
    port_base: Table,
    tests: Table,
    test_base: Table,
}

impl Labels {
    /// Pipe alphabet ID
    pub fn alpha(self, b: Tm, z: Tm, u: Tm) -> Tm {
        self.by.row(b.app(z).app(u))
    }

    pub fn port(self, b: Tm, u: Tm, p: Tm) -> Tm {
        let base = self.port_base.row(b.app(u));
        self.ports.row(base.add(p.resize(base.w())))
    }

    pub fn test(self, b: Tm, t: Tm) -> Tm {
        let base = self.test_base.row(b);
        self.tests.row(base.add(t.resize(base.w())))
    }

    pub fn pipe(self, b: Tm, z: Tm, u: Tm, q: Tm) -> Tm {
        self.qa.value(self.alpha(b, z, u), q)
    }
}

pub fn shot_z(x: Tm) -> Tm {
    x.resize(ZONE)
}
pub fn shot_q(x: Tm, u: I) -> Tm {
    x.extract(ZONE + u * PIPE, PIPE)
}

/// Assignment for a shot.
#[derive(Clone, Copy)]
pub struct Labeled {
    pub z: Cipher,
    pub qs: [Cipher; 4],
}

impl Labeled {
    pub fn fields(self) -> [Tm; 5] {
        from_fn(|i| if i == 0 { self.z.safe() } else { self.qs[i - 1].safe() })
    }
}

impl Labels {
    pub fn shot(self, b: Tm, x: Tm) -> Labeled {
        let z = self.za.cipher(b, shot_z(x));
        let qs = from_fn(|u| self.qa.cipher(self.alpha(b, z.safe(), idx(u)), shot_q(x, u)));
        Labeled { z, qs }
    }
}

#[derive(Clone, Copy)]
pub struct Assignment {
    pub sq: Tm,
    pub x: Labeled,
    pub y: Labeled,
    pub d: Tm, // field width 7
    pub ports: [Cipher; 4],
    pub test: Cipher,
}

impl Assignment {
    pub fn fields(self) -> resolution::Fields<Tm> {
        let x = self.x.fields();
        let y = self.y.fields();
        from_fn(|i| match i {
            0..=4 => y[i],
            5 => self.d,
            6..=10 => x[i - 6],
            11..=14 => self.ports[i - 11].safe(),
            15 => self.test.safe(),
            _ => self.sq,
        })
    }
}

impl Labels {
    const Y: I = SCENE + SHOT + 4;
    const T: I = Self::Y + SHOT;
    const H: I = Self::T + TICKET;

    /// Given Trial key (or just its low PAYLOAD bits).
    pub fn assign(self, key: Tm) -> Assignment {
        let sq = key.resize(SQ);
        let b = self.book.row(sq);
        let th = key.extract(Self::H + 4 * HINT, TAG);
        Assignment {
            sq,
            x: self.shot(b, key.extract(SCENE, SHOT)),
            y: self.shot(b, key.extract(Self::Y, SHOT)),
            d: key.extract(SCENE + SHOT, 4).resize(7),
            ports: from_fn(|u| {
                let h = key.extract(Self::H + u * HINT, HINT);
                Cipher::new(h, self.port(b, idx(u), h), key.extract(SQ + u * PORT, PORT))
            }),
            test: Cipher::new(th, self.test(b, th), key.extract(Self::T, TICKET)),
        }
    }
}

fn ticket(t: Ticket) -> Bv {
    let (mut tag, mut zone, mut i, mut g, mut m) = (0, 0, 0, 0, 0);
    let (mut axis, mut gap, mut j, mut qi, mut qj) = (0, 0, 0, 0, 0);
    let (mut side, mut cells, mut letters, mut case) = (0, 0, 0, 0);
    match t {
        Ticket::Cell(z) => zone = z,
        Ticket::Mark { u, g: x, m: y } => {
            tag = 1;
            i = u;
            g = x;
            m = y;
        }
        Ticket::Window { axis: a, gap: h, corners, q } => {
            tag = 2;
            axis = a;
            gap = h;
            [i, j] = corners;
            [qi, qj] = q;
        }
        Ticket::Exit { side: s, cells: c, letters: l, case: k } => {
            tag = 3;
            side = s;
            cells = c;
            case = k;
            letters = l.iter().rev().fold(0, |x, &y| x * 64 + y as I);
        }
    }
    Bv::pack(&[
        bv(2, tag),
        bv(8, zone as I),
        bv(2, i as I),
        bv(11, g as I),
        bv(24, m as I),
        bv(1, axis as I),
        bv(4, gap as I),
        bv(2, j as I),
        bv(12, qi as I),
        bv(12, qj as I),
        bv(1, side as I),
        bv(6, cells as I),
        bv(24, letters),
        bv(3, case as I),
    ])
}

impl Draft {
    pub fn labels(&self) -> Labels {
        let n = self.batches.len();
        let mut book = vec![0; 1 << SQ];
        let mut zdict = vec![];
        let mut by = vec![0; n << 9];
        let mut qs = BTreeMap::new();
        let mut ports = vec![];
        let mut port_base = vec![];
        let mut tests = Column::new(TICKET);
        let mut test_base = vec![];

        for (b, batch) in self.batches.iter().enumerate() {
            let c = &batch.book.cat;
            book[c.square] = b;
            zdict.push(c.zones.clone());
            for (z, alphas) in c.pipes.iter().enumerate() {
                for u in 0..4 {
                    by[((b << 7 | z) << 2) | u] = intern(&mut qs, alphas[u].clone());
                }
            }

            for ps in &c.ports {
                port_base.push(ports.len());
                ports.extend_from_slice(ps);
            }
            test_base.push(tests.len());
            for &t in &c.tickets {
                tests.push(&ticket(t));
            }
        }

        let mut qdict = vec![vec![]; qs.len()];
        for (v, i) in qs {
            qdict[i] = v;
        }
        Labels {
            book: list(crate::relational_algebra::bits(n), &book),
            za: Alphabet::build(8, ZONE, zdict),
            by: list(crate::relational_algebra::bits(qdict.len()), &by),
            qa: Alphabet::build(10, PIPE, qdict),
            ports: list(PORT, &ports),
            port_base: list(crate::relational_algebra::bits(ports.len()), &port_base),
            test_base: list(crate::relational_algebra::bits(tests.len()), &test_base),
            tests: Table::intern(tests),
        }
    }
}
