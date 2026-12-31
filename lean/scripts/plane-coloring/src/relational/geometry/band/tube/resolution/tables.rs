use super::*;

#[derive(Clone)]
pub(super) struct Columns<T> {
    rank: T,
    fuel: T,
    fields: Fields<T>,
    pivot: T,
    mask: T,
}
pub(super) type Acc = Columns<Column>;
pub(super) type Db = Columns<Table>;

impl Acc {
    pub fn new(n: usize) -> Self {
        let col = |w| Column::with_capacity(w, n);
        Self {
            rank: col(RANK_W),
            fuel: col(FUEL_W),
            fields: WIDTHS.map(col),
            pivot: col(3),
            mask: col(128),
        }
    }
    pub fn len(&self) -> usize {
        self.rank.len()
    }
    pub fn push(&mut self, stamp: usize, fuel: u32, fields: Fields<u32>, pivot: u8, mask: u128) {
        let push = |c: &mut Column, x| {
            assert!(bits(x) <= c.w());
            c.push(&Bv::new(c.w(), x));
        };
        assert!(fuel > 0 && (pivot as usize) < SMALL);
        push(&mut self.rank, stamp);
        push(&mut self.fuel, fuel as usize);
        for (c, x) in self.fields.iter_mut().zip(fields) {
            push(c, x as usize);
        }
        push(&mut self.pivot, pivot as usize);
        self.mask.push(&Bv::from_fn(128, |i| (mask >> (i * 64)) as u64));
    }
    pub fn finish(self, _children: [Table; 2]) -> Db {
        Db {
            rank: Table::lit(self.rank),
            fuel: Table::lit(self.fuel),
            fields: self.fields.map(Table::lit),
            pivot: Table::lit(self.pivot),
            mask: Table::lit(self.mask),
        }
    }
}

impl Db {
    pub fn row(&self, ix: Tm) -> Data {
        Data {
            rank: self.rank.row(ix),
            fuel: self.fuel.row(ix),
            fields: self.fields.map(|t| t.row(ix)),
            pivot: self.pivot.row(ix),
            mask: self.mask.row(ix),
        }
    }
}
