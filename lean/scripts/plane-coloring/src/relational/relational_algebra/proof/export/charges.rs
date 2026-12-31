//! Aggregate backend costs for reports and job planning.
use super::*;

/// Job-local sharing: reblocked column, gather source, or dictionary
/// (approximate one dictionary prep per demanded grid).
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(super) enum Shared {
    Grid(Col, usize),
    Dict(Col, usize),
    Source(Col, usize, bool),
}

pub(super) enum Charge {
    Here(Cost),
    Share(Shared, Cost),
}

fn dict(c: Col, grid: usize) -> Charge {
    Charge::Share(Shared::Dict(c, grid), Goal::Sorted(c).cost_at(grid))
}

fn column(c: Col, cfg: &BackendConfig, mut bill: impl FnMut(Charge)) {
    let g = c.grid(cfg);
    if c.piggy().is_some() {
        bill(Charge::Here(c.cost_at(g)));
        return;
    }

    let op = c.op();
    for t in op.args() {
        let h = t.grid(cfg);
        if h != g && t.n() > h.min(g) {
            bill(Charge::Share(Shared::Grid(t, g), t.regrid(h, g)));
        }
    }

    use col::Op::*;
    if let Rank(_, t, _) = op {
        bill(dict(t, g));
    }
    let direct = c.charge(g, |t, rank, cost| {
        bill(Charge::Share(Shared::Source(t, g, rank), cost));
    });
    bill(Charge::Here(direct));
}

fn goal(goal: Goal, cfg: &BackendConfig) -> Charge {
    let grid = goal.col().grid(cfg);
    match goal {
        Goal::Sorted(c) => dict(c, grid),
        Goal::All(_) => Charge::Here(goal.cost_at(grid)),
    }
}

pub(super) fn charges(
    cols: &[Col],
    goals: &[Goal],
    cfg: &BackendConfig,
    mut bill: impl FnMut(Charge),
) {
    for &c in cols {
        column(c, cfg, &mut bill);
    }
    for &g in goals {
        bill(goal(g, cfg));
    }
}

/// Raw payload size.
pub(super) fn bytes(c: Col) -> usize {
    (c.n() * c.w()).div_ceil(8)
}

/// Incremental cost of spilling a column to disk.
pub(super) fn spill(c: Col, cfg: &BackendConfig) -> Cost {
    let r = c.grid(cfg);
    let n = c.n().div_ceil(r);
    let bytes = bytes(c);
    let payload = match c.op() {
        col::Op::Data(d) if !d.one_chunk() || n <= 1 => 0, // assuming deduplication
        col::Op::Lit(..) => bytes.min((c.w() * 2 * r).div_ceil(8)),
        _ => bytes,
    };
    Cost::new(100 * n + bytes / 80, n * 500 + payload)
}

/// Cost of reading a column previously spilled.
pub(super) fn load(c: Col, cfg: &BackendConfig) -> Cost {
    let n = c.n().div_ceil(c.grid(cfg));
    Cost::new(80 * n + bytes(c) / 80, n * 250)
}
