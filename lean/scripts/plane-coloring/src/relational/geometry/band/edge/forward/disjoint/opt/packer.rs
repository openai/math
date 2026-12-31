//! DAG interning. Reuse by conclusion, even if the proof differs.

use super::*;

pub(super) struct DAG<'a> {
    ports: &'a Ports,
    end: End,
    dag: &'a mut Dag,
    ids: HashMap<(u32, u32, [Sel; 2]), u32>,
}

impl<'a> DAG<'a> {
    pub(super) fn new(ports: &'a Ports, end: End, dag: &'a mut Dag) -> Self {
        Self { ports, end, dag, ids: HashMap::new() }
    }

    fn add(&mut self, x: Item) -> u32 {
        *self.ids.entry((x.lo, x.hi, x.sel)).or_insert_with(|| {
            let i = small(self.dag.items.len());
            self.dag.items.push(x);
            i
        })
    }

    pub(super) fn terminal(&mut self, sel: Sel, c: Clip, s: u32) -> u32 {
        let x = &self.ports.slots[c as I];
        self.add(Item {
            stamp: s,
            side: self.end.side,
            lo: small(x.lo),
            hi: small(x.hi),
            sel: [sel, Sel::Any],
            how: How::Terminal(x.p),
        })
    }

    pub(super) fn join(&mut self, u: u32, v: u32) -> u32 {
        let a = self.dag.items[u as I];
        let b = self.dag.items[v as I];
        let all = [a.sel[0], a.sel[1], b.sel[0], b.sel[1]];
        let mut sel = [Sel::Any; 2];

        let mut i = 0;
        for x in all {
            if sel.contains(&x)
                || x == Sel::Any
                || (matches!(x, Sel::Label(..))
                    && all.iter().any(|&y| matches!(y,Sel::Ray(z) if self.end.label(z)==x)))
            {
                continue;
            }
            sel[i] = x;
            i += 1;
        }
        if sel[0] < sel[1] {
            sel.swap(0, 1);
        }
        assert!(a.lo < b.lo && b.lo <= a.hi + 1 && a.hi < b.hi);
        self.add(Item {
            stamp: a.stamp.max(b.stamp),
            side: a.side,
            lo: a.lo,
            hi: b.hi,
            sel,
            how: How::Join(u, v),
        })
    }

    pub(super) fn goal(&mut self, [x, y]: Query, item: u32) {
        self.dag.goals.push(Goal { side: self.end.side, x, y, item });
    }
}
