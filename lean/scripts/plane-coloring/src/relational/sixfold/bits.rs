//! Notations for the finite certificate generator aligned to the scalar
//! operations and layouts in `Sixfold/Cut/Bits.lean`.

use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Raw(pub u64);

pub type Mark = u64;
pub type Supply = [Mark; 6];

pub const fn cardinality_bits(k: u32) -> Mark {
    let mut m = 0;
    let mut p = 0usize;
    while p < 64 {
        if p.count_ones() == k {
            m |= 1 << p;
        }
        p += 1;
    }
    m
}

pub const PAIR_BITS: Mark = cardinality_bits(2);

impl Raw {
    pub fn slot(self, i: usize) -> usize {
        ((self.0 >> (6 * i)) & 63) as usize
    }

    pub fn rot(self) -> Raw {
        Raw(self.0 >> 6 | (self.0 & 63) << 30)
    }

    pub fn mark(self) -> Mark {
        let mut m = 0;
        for i in 0..3 {
            let (p, q) = (self.slot(i), self.slot(i + 3));
            m |= 1 << p | 1 << q;
            if (p | q).count_ones() == 4 {
                m |= 1 << (p | q);
            }
        }
        m
    }

    pub fn supply(self) -> Supply {
        std::array::from_fn(|i| {
            let p = self.slot(i);
            let mut m = 1 << p;
            for a in 0..6 {
                if p & (1 << a) == 0 {
                    m |= 1 << (1 << a);
                }
            }
            m
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Sy(pub u16);

pub const ROT: Sy = Sy(2);

type Perm = [usize; 6];
struct ColorData {
    color: Perm,
    palette: [u8; 64],
}

impl ColorData {
    fn new(n: u16) -> Self {
        let gates = [
            (0, 1),
            (2, 3),
            (4, 5),
            (0, 2),
            (2, 4),
            (0, 2),
            (1, 3),
            (3, 5),
            (1, 3),
            (0, 1),
            (2, 3),
        ];
        let color = std::array::from_fn(|mut c| {
            for (k, (i, j)) in gates.into_iter().enumerate() {
                if n & (1 << k) != 0 && (c == i || c == j) {
                    c ^= i ^ j;
                }
            }
            c
        });
        let palette =
            std::array::from_fn(|p| (0..6).map(|c| (((p >> c) & 1) as u8) << color[c]).sum());
        Self { color, palette }
    }

    fn mark(&self, mut m: Mark) -> Mark {
        let mut out = 0;
        while m != 0 {
            out |= 1 << self.palette[m.trailing_zeros() as usize];
            m &= m - 1;
        }
        out
    }
}

fn key(color: Perm) -> usize {
    color.into_iter().fold(0, |a, c| 6 * a + c)
}

struct Group {
    data: Vec<ColorData>,
    by_perm: Vec<Option<Sy>>,
    all: Vec<Sy>,
}
impl Group {
    fn data(&self, s: Sy) -> &ColorData {
        &self.data[(s.0 >> 4) as usize]
    }
    fn sym(&self, color: Perm) -> Sy {
        self.by_perm[key(color)].unwrap()
    }
}

fn group() -> &'static Group {
    static G: OnceLock<Group> = OnceLock::new();
    G.get_or_init(|| {
        let mut data = vec![];
        let mut by_perm = vec![None; 6usize.pow(6)];
        let mut all = vec![];
        for n in 0..2048 {
            let d = ColorData::new(n);
            by_perm[key(d.color)].get_or_insert_with(|| {
                let s = Sy(n << 4);
                all.push(s);
                s
            });
            data.push(d);
        }
        assert_eq!(all.len(), 720);
        Group { data, by_perm, all }
    })
}

impl Sy {
    /// One encoding per color permutation; increasing, identity first.
    pub fn colors() -> &'static [Sy] {
        &group().all
    }
    pub fn rev(self) -> bool {
        self.0 & 1 != 0
    }
    pub fn turn(self) -> usize {
        ((self.0 >> 1) & 7) as usize
    }
    pub fn variant(self, rev: bool, turn: usize) -> Sy {
        Sy((self.0 & !15) | ((turn % 6) as u16) << 1 | rev as u16)
    }

    pub fn source(self, i: usize) -> usize {
        let k = (i + self.turn()) % 6;
        if self.rev() { (6 - k) % 6 } else { k }
    }

    pub fn word(self, w: Raw) -> Raw {
        let d = group().data(self);
        let mut v = 0;
        for i in 0..6 {
            v |= (d.palette[w.slot(self.source(i))] as u64) << (6 * i);
        }
        Raw(v)
    }

    pub fn mark(self, m: Mark) -> Mark {
        group().data(self).mark(m)
    }

    pub fn supply(self, x: Supply) -> Supply {
        let d = group().data(self);
        std::array::from_fn(|i| d.mark(x[self.source(i)]))
    }

    /// Inverse on words; uses a canonical encoding.
    pub fn inv(self) -> Sy {
        let g = group();
        let mut p = [0; 6];
        for (i, j) in g.data(self).color.iter().enumerate() {
            p[*j] = i;
        }
        let turn = if self.rev() { self.turn() } else { 12 - self.turn() };
        g.sym(p).variant(self.rev(), turn)
    }
}
