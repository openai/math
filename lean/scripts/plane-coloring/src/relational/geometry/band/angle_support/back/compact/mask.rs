//! Compact-only blocker for exclusions used as prior `E.Sym` losses
//! (missing from job input). These need not be angular losses. Group
//! the rays into a mask for each (link, stamp). Citing one mask on all
//! witnesses makes it possible to reuse static geometry filtering,
//! independent of context.
//!
//! As elsewhere, untrusted, used only to generate certificate inputs.

use super::*;

const K: usize = 109;
const Y: usize = 18;
const Z: usize = 4;
const SP: usize = 7;
pub const BITS: usize = 6;

pub const NAME: &str = "ang/E/Sym/Mask";

/// Token-indexed masks; token zero is a universal, empty mask.
#[derive(Copy, Clone)]
pub struct Mask(&'static std::cell::OnceCell<Data>);

#[derive(Copy, Clone)]
struct Data {
    rw: usize,
    head: Table,
    shape: Table,
    ids: Table,
    zone: Tm,
    position: Table,
    words: Table,
}

impl Mask {
    fn data(self) -> Data {
        *self.0.get().unwrap()
    }

    /// Latest token applicable to k with rank < t (assuming t>0).
    /// Masks monotone on static domain, so this also covers any
    /// losses logged at lower ranks for the same link.
    pub fn token(self, k: Tm, t: Tm) -> Tm {
        let idx = self.data().head.rank(k.app(t)).sub(Tm::nat(self.data().head.bits(), 1));
        self.matches(k, idx).mux(idx, Tm::zero(idx.w()))
    }

    fn matches(self, k: Tm, ix: Tm) -> Tm {
        k.eqb(self.data().head.row(ix).extract(self.data().rw, K))
    }

    pub fn zone(self, y: Tm) -> Tm {
        self.data().zone.at(y)
    }

    /// Local position within a zone and spine, may alias.
    pub fn pos(self, y: Tm) -> Tm {
        self.data().position.row(y)
    }

    /// Dictionary ID of the mask in one zone.
    pub fn id(self, ix: Tm, z: Tm) -> Tm {
        self.from_shape(self.data().shape.row(ix), z)
    }
    fn from_shape(self, shape: Tm, z: Tm) -> Tm {
        self.data().ids.row(shape.app(z))
    }

    pub fn chunk(self, pos: Tm) -> Tm {
        pos.extract(BITS, pos.w() - BITS)
    }

    pub fn bitmap(self, id: Tm, chunk: Tm) -> Tm {
        self.data().words.row(id.app(chunk))
    }

    pub fn member(self, id: Tm, pos: Tm) -> Tm {
        self.bitmap(id, self.chunk(pos)).lshr(pos.resize(BITS)).resize(1)
    }

    pub fn dynamic(self, s: &mut Session, a: Atom) {
        let ix = self.token(Tm::var(K + Y, 0).resize(K), Tm::var(self.data().rw, 2));
        s.cite_dynamic(a, NAME, ix);
    }
}

mod dictionary;
mod forest;
mod proof;

pub(super) fn take<'a>(
    p: &mut Pack<'a>,
    i: &'a Instance,
    prefix: &str,
    sink: &mut Logs,
) -> Option<Mask> {
    if prefix != "E" {
        return None;
    }
    // Group early to save peak memory during sealing of large ledgers.
    let mut map = HashMap::new();
    if let Some(log) = sink.rows.remove(&Why::Prior(Pred::Sym)) {
        let mut current = Bv::zero(0);
        let mut row = vec![];
        for (k, r) in log.key.iter().zip(log.rank) {
            let link = k.resize(K);
            if current != link {
                if !row.is_empty() {
                    map.insert(current, row);
                }
                current = link;
                row = map.remove(&current).unwrap_or_default();
            }
            row.push((r, k.extract(K, Y).to_usize() as u32));
        }
        if !row.is_empty() {
            map.insert(current, row);
        }
    }
    let mut groups = map.into_iter().collect::<Vec<_>>();
    groups.sort_unstable_by(|a, b| a.0.cmp(&b.0));

    // One per Pack; like RA arenas kept until process exit.
    let m = Mask(Box::leak(Box::new(std::cell::OnceCell::new())));
    p.postseal(move |p| {
        let forest = forest::build(p, i, groups);
        let claims = dictionary::compile(p.rank_w(), i, forest, m);
        proof::register(p, claims);
    });
    Some(m)
}
