//! Project row keys to a smaller dictionary for amortized checks.
use super::*;

/// Deduplicated dictionary. Each key is a tuple.
#[derive(Clone, Copy)]
pub struct Dict<const N: I> {
    id: Table,
    fields: [Table; N],
}

impl<const N: I> Dict<N> {
    /// Unary projection, keeping active rows only.
    pub fn new(n: I, active: Tm, fields: [Tm; N]) -> Self {
        let x = Tm::index(n);
        let mut terms = vec![active];
        terms.extend(fields);
        let rows = Column::from_fn(x.w(), n, |i| bv(x.w(), i));
        let cols = crate::relational_algebra::Program::new(&[x], &terms).eval(n, &[&rows]);

        let mut keep = vec![];
        for i in 0..n {
            if cols[0].get(i).to_bool() {
                keep.push((from_fn::<_, N, _>(|j| cols[j + 1].get(i)), i));
            }
        }
        keep.sort_unstable();

        let mut ids = vec![0; n];
        let mut dict = fields.map(|f| Column::new(f.w()));
        let mut last = None;
        let mut k = 0;
        for (row, i) in keep {
            if last.as_ref() != Some(&row) {
                for j in 0..N {
                    dict[j].push(&row[j]);
                }
                k += 1;
                last = Some(row);
            }
            ids[i] = k - 1;
        }

        Self { id: list(bits(k), &ids), fields: dict.map(Table::intern) }
    }
    pub fn n(self) -> I {
        self.fields[0].n()
    }
    pub fn id(self, i: Tm) -> Tm {
        self.id.row(i)
    }
    pub fn row(self, id: Tm) -> [Tm; N] {
        self.fields.map(|t| t.row(id))
    }
    /// Check to justify indexing a key.
    pub fn covers(self, i: Tm, fields: [Tm; N]) -> Tm {
        let id = self.id(i);
        let row = self.row(id);
        id.below(self.n()).and(Tm::all(&from_fn::<_, N, _>(|j| fields[j].eqb(row[j]))))
    }
}
