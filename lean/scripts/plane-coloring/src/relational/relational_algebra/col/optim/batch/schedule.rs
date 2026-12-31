use super::*;

/// List of groups.
#[derive(Default)]
pub(super) struct Schedule {
    order: Vec<Col>,
    starts: Vec<usize>,
}

impl Schedule {
    fn push(&mut self, jobs: &[Col]) {
        self.starts.push(self.order.len());
        self.order.extend(jobs);
    }

    pub(super) fn groups(&self) -> impl DoubleEndedIterator<Item = &[Col]> {
        self.starts.iter().enumerate().map(|(i, &s)| {
            let e = self.starts.get(i + 1).copied().unwrap_or(self.order.len());
            &self.order[s..e]
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Tag {
    /// Lookups, same source length and query column
    Horizontal(usize, Col),
    /// Short queries, same payload base (modulo slicing) and query width class
    Vertical(Col, usize),
    /// Rank short queries, same table and output width
    Rank(Col, usize),
}

struct Info {
    tags: Vec<Tag>,
    step: usize,
}

// Missing entry = untagged
type Infos = HashMap<Col, Info>;

fn opportunities(cfg: &Batch, nodes: &[Col]) -> Infos {
    let mut info = Infos::new();
    let mut freq = HashMap::<Tag, usize>::new();

    for &c in nodes {
        let (scale, tags) = match c.op() {
            Op::Lookup(t, q) if !rank_lookup(t, q) => {
                let m = t.n();
                let h = Tag::Horizontal(m, q);
                if q.n() <= cfg.short(m) {
                    (m, vec![h, Tag::Vertical(pack::view(t).base(), class(q))])
                } else {
                    (m.max(q.n()), vec![h])
                }
            }
            Op::Rank(k, t, q) if q.n() <= cfg.short(t.n()) => (t.n(), vec![Tag::Rank(t, k)]),
            _ => continue,
        };
        for &tag in &tags {
            *freq.entry(tag).or_default() += 1;
        }

        // Same for nodes sharing a tag. Powers of 16, capped.
        let step = 1 << (4 * bits(scale).saturating_sub(13).div_ceil(2).min(7));
        info.insert(c, Info { tags, step });
    }
    info.retain(|_, i| {
        i.tags.retain(|t| freq[t] > 1);
        !i.tags.is_empty()
    });
    info
}

pub(super) fn make(cfg: &Batch, nodes: Vec<Col>) -> Schedule {
    let info = opportunities(cfg, &nodes);
    let initial = Schedule { starts: (0..nodes.len()).collect(), order: nodes };
    if info.is_empty() {
        return initial;
    }
    let pass = sweep(&info, false, initial.groups());
    drop(initial);
    let back = sweep(&info, true, pass.groups().rev());
    drop(pass);
    sweep(&info, false, back.groups().rev())
}

#[derive(Default)]
struct Wave {
    tagged: Vec<Col>,
    rest: Vec<Col>,
}

/// In either direction, input/output are topological schedules in
/// that direction: predecessors (in sweep direction) are in
/// strictly earlier groups.
fn sweep<'a>(info: &Infos, backward: bool, order: impl Iterator<Item = &'a [Col]>) -> Schedule {
    let mut deps = HashMap::new();
    let mut recent = HashMap::new();
    let mut waves = BTreeMap::<usize, Wave>::new();

    for jobs in order {
        let bound = if backward {
            jobs.iter().map(|c| deps.remove(c).unwrap_or(0usize)).max().unwrap()
        } else {
            jobs.iter().flat_map(|c| c.op().args()).map(|x| deps[&x]).max().unwrap_or(0)
        };

        let time = if let Some(i) = info.get(&jobs[0]) {
            let tags = || jobs.iter().flat_map(|c| &info[c].tags);
            // Assign on grid, strictly after predecessors. Also at least
            // previous time for these tags (to coalesce where possible).
            let align = tags().filter_map(|t| recent.get(t)).copied().max().unwrap_or(0);
            let time = (bound + 1).next_multiple_of(i.step).max(align);
            for &t in tags() {
                recent.insert(t, time);
            }
            waves.entry(time).or_default().tagged.extend(jobs);
            time
        } else {
            waves.entry(bound).or_default().rest.extend(jobs);
            bound
        };

        if backward {
            for arg in jobs.iter().flat_map(|c| c.op().args()) {
                let b = deps.entry(arg).or_default();
                *b = time.max(*b);
            }
        } else {
            for &c in jobs {
                deps.insert(c, time);
            }
        }
    }
    drop(deps);
    drop(recent);
    let mut s = Schedule::default();
    for wave in waves.values() {
        components(info, &wave.tagged, &mut s);
        for c in &wave.rest {
            s.push(std::slice::from_ref(c));
        }
    }
    s
}

/// Connected components within this wave. As we assign times to
/// whole groups, input groups stay together.
fn components(info: &Infos, jobs: &[Col], out: &mut Schedule) {
    let mut incidence = HashMap::new();
    for (i, c) in jobs.iter().enumerate() {
        for &t in &info[c].tags {
            incidence.entry(t).or_insert_with(Vec::new).push(i);
        }
    }
    let mut seen = vec![false; jobs.len()];
    let mut group = vec![];
    for (i, &c) in jobs.iter().enumerate() {
        if seen[i] {
            continue;
        }
        seen[i] = true;
        group.clear();
        group.push(c);
        let mut pos = 0;
        while pos < group.len() {
            for t in &info[&group[pos]].tags {
                if let Some(next) = incidence.remove(t) {
                    for j in next {
                        if !seen[j] {
                            seen[j] = true;
                            group.push(jobs[j]);
                        }
                    }
                }
            }
            pos += 1;
        }
        out.push(&group);
    }
}
