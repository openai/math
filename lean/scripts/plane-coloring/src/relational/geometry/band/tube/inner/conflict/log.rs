//! Proof log. Intern masks (pivot in low 3 bits). Rows correspond
//! to distinct cubes.

use super::*;

#[derive(Clone, Copy)]
pub struct Link {
    row: Id,
    mask: u32,
    pub l: Id, // NONE for leaf
    pub r: Id, // for leaf, leaf id
}

impl Link {
    pub fn pivot(self) -> I {
        self.mask as I & 7
    }
}

pub struct Log<L> {
    pub nodes: Vec<Link>,
    pub leaves: Vec<L>,
    pub cubes: Vec<Cube>,
    masks: Vec<Mask>,
    index: HashMap<Mask, u32>,
    /// half-interval starts; Node index → stage ID
    pub stages: Vec<(I, I)>,
}

impl<L> Log<L> {
    pub fn new() -> Self {
        Self {
            nodes: vec![],
            leaves: vec![],
            cubes: vec![],
            masks: vec![],
            index: HashMap::new(),
            stages: vec![],
        }
    }

    pub fn add(&mut self, row: I, pivot: I, mask: Mask, l: Id, r: Id) -> Id {
        let m = *self.index.entry(mask).or_insert_with(|| {
            let slot = id(self.masks.len() * 8);
            self.masks.push(mask);
            slot
        });
        let i = id(self.nodes.len());
        self.nodes.push(Link { row: id(row), mask: m + pivot as u32, l, r });
        i
    }

    pub fn clause(&self, i: Id) -> Clause {
        let n = self.nodes[i as I];
        Clause { cube: self.cubes[n.row as I], pivot: n.pivot(), mask: self.masks[n.mask as I / 8] }
    }
}
