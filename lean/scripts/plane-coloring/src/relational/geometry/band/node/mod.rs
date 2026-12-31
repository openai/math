//! Context splitter and local solver for Band certificates.
//!
//!
//! This is an untrusted certificate generator specific to that proof.
//! Rather than the full profile enumeration with world locations, we use a
//! dynamic refinement tree with queries on counts. A query answers yes
//! precisely if a specified pipe set is witnessed at some angle (or at
//! least two angles for a 'twice' query). The yes side gives a persistent
//! existence requirement ('mark'). We privilege earlier yes answers,
//! lexicographically, in choosing a frame for each node.
//!
//! Interpret the context and node predicates in the local configuration.

use super::*;
mod certify;
mod charge;
mod contract;
mod dictionary;
mod lane;
mod pressure;
mod solve;
mod trace;
mod tree;
use lane::*;
use trace::*;

use angle_support::Catalog;
use std::path::Path;

/// Solver state. Permanent Context IDs: indices in vs.
/// Entries no longer on the frontier (dead or split) have live() false.
/// Context IDs never reused.
pub struct Nodes {
    pub vs: Vec<VVert>,
    pub epoch: I,
    file: NodeData,
}

/// Mutable frontier entry.
///
/// If !live(), only ctx, t, sym are for use (other fields may deallocate).
/// If live(), a and tunes needn't actually be nonempty; deactivation is
/// explicit to allow logging the ban on Has.
///
/// Callers may restrict a and tunes of live entries. Maintain sorted
/// tunes. Maintain pair table symmetric, clean (ps sorted). No symmetry
/// by frame is required. Removed entries must be banned recoverably in
/// the ledger, or by direct projection. May use that
///
/// * Has projected from Sym.
/// * Sym of endpoints projected from Pair.
/// * Pair constraints projected from Beat.
///
/// For example, removing p also bars any pair involving p.
#[derive(Clone)]
pub struct VVert {
    pub ctx: I,
    pub t: I,

    /// Group K.
    pub sym: Vec<G>,

    /// Mark IDs used here, length n ≤ 27. Press or split may change list.
    pub marks: Vec<I>,
    pub n: I,
    /// Bit `i` is `twice(marks[i])`.
    pub twice: u32,
    /// Per pipe, hits bit mask for marks.
    pub dot: Vec<u32>,

    /// Pair table on Sym domain (Sym iff gap zero pair).
    pub a: Dyads,
    /// Possible catalog IDs (all rotations), sorted. Only for D/P types.
    pub tunes: Vec<u32>,

    live: bool,
    /// Number of root icon questions settled.
    prefix: I,
    cache: Option<u64>,
}

impl VVert {
    pub fn live(&self) -> bool {
        self.live
    }

    fn dom(&self) -> Mask {
        self.a.ps.iter().copied().collect()
    }

    fn retire(&mut self) {
        self.live = false;
        self.tunes = vec![];
        self.dot = vec![];
        self.a = Dyads { ps: vec![], ord: vec![], mat: vec![] };
    }
}

/// Data used by the support-claim derivations.
#[derive(Default)]
pub struct NodeData {
    trace: Trace,
    pub entries: Vec<Entry>,
}

/// The subtree occupies the inclusive preorder interval `[tin,last]`. Numbering starts at the
/// first root and runs across all roots.
#[derive(Clone)]
pub struct Entry {
    pub t: I,
    pub sym: Vec<G>,
    /// Index of the group together with its type.
    pub grp: I,
    pub parent: Option<I>,
    pub children: Option<[I; 2]>,
    /// Epoch created (0 at roots).
    pub birth: I,
    pub tin: I,
    pub last: I,

    /// Question on edge from parent.
    pub yes: bool,
    pub twice: bool,
    pub mask: Mask,
    /// Last mark ancestor, else root.
    pub keep: I,
    // Extras not used at proof time.
    lane: Option<I>,
    base: bool,
}

impl Nodes {
    /// Initialize four roots (ID = type) at epoch 0.
    pub fn new(src: &Source, cat: &Catalog) -> Self {
        let mut vs = vec![];
        let mut file = NodeData::default();
        for t in 0..4 {
            let h = &src.pair[t];
            let dom: Mask = (0..h.len()).filter(|&p| h[p][0].get(p)).collect();
            let mut a = Dyads::new(t, &dom);
            for p in dom.iter() {
                for d in 0..12 {
                    for q in h[p][d].and(&dom).iter() {
                        a.add(p, d, q);
                    }
                }
            }
            let sym = ty(t).sym.clone();
            let tunes = if t < T { (0..small(cat.ways(t).recs.len())).collect() } else { vec![] };
            file.entries.push(Entry {
                t,
                sym: sym.clone(),
                parent: None,
                children: None,
                birth: 0,
                lane: None,
                base: false,
                keep: t,
                grp: 0,
                tin: 0,
                last: 0,
                yes: false,
                twice: false,
                mask: Mask::default(),
            });
            vs.push(VVert {
                ctx: t,
                t,
                sym,
                marks: vec![],
                n: 0,
                twice: 0,
                dot: vec![0; h.len()],
                a,
                tunes,
                live: true,
                prefix: 0,
                cache: None,
            });
        }
        Nodes { vs, epoch: 0, file }
    }

    pub fn save(&self, dir: &Path) {
        self.file.write_dump(dir.join("node.bin"));
    }
}

dump_impl!(Nodes, vs, epoch, file);
dump_impl!(VVert, ctx, t, sym, marks, n, twice, dot, a, tunes, live, prefix, cache);
dump_impl!(NodeData, trace, entries);
dump_impl!(
    Entry, t, sym, grp, parent, children, birth, tin, last, yes, twice, mask, keep, lane, base
);
dump_impl!(Dyads, ps, ord, mat);
dump_impl!(G, 0);
impl<T: Dump> Dump for Bitset<T> {
    fn dump(&self, w: &mut impl std::io::Write) {
        self.0.dump(w);
    }
    fn undump(r: &mut impl std::io::Read) -> Self {
        Self(T::undump(r))
    }
}

impl NodeData {
    fn index(&mut self) {
        fn dfs(t: &mut NodeData, i: I, n: &mut I) {
            t.entries[i].tin = *n;
            *n += 1;
            if let Some([l, r]) = t.entries[i].children {
                dfs(t, l, n);
                dfs(t, r, n);
            }
            t.entries[i].last = *n - 1;
        }
        let mut n = 0;
        for i in 0..4 {
            dfs(self, i, &mut n);
        }
        assert_eq!(n, self.entries.len());
        let mut map = BTreeMap::new();
        for e in &mut self.entries {
            let n = map.len();
            e.grp = *map.entry((e.t, e.sym.clone())).or_insert(n);
        }
    }
}

impl BandComponent for NodeData {
    fn register<'a>(
        &'a self,
        _k: &'a BandData,
        i: &'a crate::relational_rules::Instance,
        r: &mut Register<'a>,
    ) {
        if i.scalars.contains_key("N.TreeGet") {
            contract::register(i, r);
            certify::register(self, i, r);
        }
    }

    fn dictionary(&self, _k: &BandData, args: &mut crate::relational_rules::Args) {
        dictionary::fill(self, args);
        tree::fill(self, args);
        charge::fill(self, args);
    }

    fn load(dir: &Path) -> Self {
        let path = dir.join("node.bin");
        let mut x = if path.exists() {
            Self::read_dump(path)
        } else {
            let src = source();
            Nodes::new(src, &Catalog::new(src)).file
        };
        x.index();
        x
    }
}
