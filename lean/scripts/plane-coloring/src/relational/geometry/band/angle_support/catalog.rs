use super::*;

/// A tune; local pipe ids.
pub type Tune = [u16; 6];

/// Rotate to start at index `j` (0..5).
pub fn spin(mut t: Tune, j: usize) -> Tune {
    t.rotate_left(j);
    t
}

/// Metainfo on a tune orbit.
#[derive(Clone, Copy, Debug)]
pub struct Rec {
    /// Representative (lex-min).
    pub tune: Tune,
    /// Endpoint states (before,after). See Ways.states.
    pub st: [u16; 2],
}

/// All per-type static tunes, in catalog order.
pub struct Ways {
    pub recs: Vec<Rec>,
    /// States as quiet tunes.
    pub states: Vec<Tune>,
    /// Rotations indexed first by state, then by amount.
    pub rot: Vec<[u16; 6]>,
    ids: HashMap<Tune, u32>,
}

impl Ways {
    /// Return id and j s.t. spin(representative,j) == t.
    /// If ambiguous, use inverse of least rotation to representative.
    pub fn find(&self, t: Tune) -> Option<(u32, usize)> {
        let (s, j) = (0..6).map(|j| (spin(t, j), j)).min().unwrap();
        self.ids.get(&s).map(|&i| (i, (6 - j) % 6))
    }
}

/// Static universe. We take every rotational class admitted by the initial
/// pair table. Computing mild context-independent supersets once is useful
/// both in the solver and to keep the checks modular.
pub struct Catalog {
    crowns: [Ways; 2],
    /// Neighboring quiet pipe indexed by type, pipe, and side. For crowns this includes
    /// sign information. At a non-crown we want regular readings with
    /// neighboring pipe quiet (single letter on both sides).
    pub quiet: [Vec<[u16; 2]>; 4],
}

impl Catalog {
    pub fn ways(&self, t: usize) -> &Ways {
        &self.crowns[t]
    }
    pub fn rec(&self, t: usize, id: u32) -> &Rec {
        &self.crowns[t].recs[id as usize]
    }

    /// Initialize after stock open(), on the same Source used to build the
    /// Atlas (pair table after paths).
    pub fn new(s: &Source) -> Self {
        let quiet = from_fn(Self::make_quiet);
        let crowns = from_fn(|t| Self::build(&s.pair[t], &quiet[t]));
        Self { crowns, quiet }
    }

    fn make_quiet(t: usize) -> Vec<[u16; 2]> {
        let ps = &ty(t).p;
        ps.iter()
            .map(|p| {
                [p.l, p.r].map(|letter| {
                    short(
                        ps.iter()
                            .position(|q| {
                                !q.on()
                                    && q.l == letter
                                    && q.r == letter
                                    && (t >= T || q.near == (p.near & letter))
                            })
                            .unwrap(),
                    )
                })
            })
            .collect()
    }

    fn build(pairs: &Table, quiet: &[[u16; 2]]) -> Ways {
        // Intern quiet states in encounter order, grouped by rotational class.

        let mut states = vec![];
        let mut si = HashMap::new();
        let mut intern = |t| {
            if !si.contains_key(&t) {
                for j in 0..6 {
                    let r = spin(t, j);
                    if si.contains_key(&r) {
                        break;
                    }
                    si.insert(r, short(states.len()));
                    states.push(r);
                }
            }
            si[&t]
        };
        let m = (0..quiet.len()).filter(|&p| pairs[p][0].get(p)).collect();
        let mut recs = vec![];
        sext(pairs, [m; 6], |x| {
            let tune = x.map(short);
            if (1..6).any(|j| spin(tune, j) < tune) {
                return;
            }
            let st = from_fn(|r| intern(x.map(|p| quiet[p][r])));
            recs.push(Rec { tune, st });
        });

        recs.sort_unstable_by_key(|r| (r.st, r.tune));
        let rot = states.iter().map(|&t| from_fn(|j| si[&spin(t, j)])).collect();
        let ids = recs.iter().enumerate().map(|(i, rec)| (rec.tune, small(i))).collect();
        Ways { recs, states, rot, ids }
    }
}
