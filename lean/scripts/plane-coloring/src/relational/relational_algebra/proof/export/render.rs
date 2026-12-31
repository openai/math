//! Binary encoding for the scalar proof DAG. See Lean RA.Render.

use super::*;

fn emit_row(out: &mut Sink, p: Pf) {
    let row = p.get();
    let deps = {
        let mut deps = Vec::new();
        row.step.for_deps(|q| deps.push(q));
        deps
    };

    out.nat(p.id());
    out.nat(row.lhs.id());
    out.nat(row.rhs.id());
    out.nat(deps.len());
    for q in deps {
        out.nat(q.id());
    }
    match &row.step {
        Step::Hyp => out.nat(0),
        Step::Refl => out.nat(1),
        Step::Symm(_) => out.nat(2),
        Step::Trans(q, _) => {
            out.nat(3);
            out.nat(q.get().rhs.id());
        }
        Step::Congr(_) => out.nat(4),
        Step::Refute(_) => out.nat(5),
        Step::Apply(thm, xs, _) => {
            out.nat(6);
            out.nat(thm.id());
            out.nat(xs.len());
            for x in xs {
                out.nat(x.id());
            }
        }
        Step::Unfold(table, x, _) => {
            out.nat(7);
            out.nat(table.id());
            out.nat(x.id());
        }
        Step::Call(name, args) => {
            out.nat(8);
            out.string(name);

            // Pr arguments must be trailing (encoded in deps above).
            let n = args.iter().filter(|a| !matches!(a, Pr(_))).count();
            out.nat(n);
            for &arg in &args[..n] {
                match arg {
                    Nat(k) => {
                        out.nat(0);
                        out.nat(k);
                    }
                    Term(t) => {
                        out.nat(1);
                        out.nat(t.id());
                    }
                    Col(t) => {
                        out.nat(2);
                        out.nat(t.id());
                    }
                    Sorted(t) => {
                        out.nat(3);
                        out.nat(t.id());
                    }
                    TrueRefl => out.nat(4),
                    Closed(th) => {
                        out.nat(5);
                        out.nat(th.id());
                    }
                    Pr(_) => panic!("proof arguments to Call must be trailing"),
                }
            }
        }
    }
}

pub(super) fn emit(out: &mut Sink, pfs: &[Pf], thms: &[Thm]) {
    out.nat(pfs.len());
    for &p in pfs {
        emit_row(out, p);
    }

    out.nat(thms.len());
    for &t in thms {
        let thm = t.get();
        out.nat(t.id());
        out.nat(thm.vars.len());
        for x in &thm.vars {
            out.nat(x.id());
        }
        out.nat(thm.hyps.len());
        for h in &thm.hyps {
            out.nat(h.id());
        }
        out.nat(thm.concl.id());
        match thm.how {
            How::Check(_) => out.nat(0),
            How::Proof(p) => {
                let nodes = p.postorder();
                out.nat(nodes.len());
                for q in nodes {
                    out.nat(q.id());
                }
            }
        }
    }
}
