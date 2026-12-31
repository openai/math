//! Expand finite plane-coloring witnesses into instructions for the Lean proof constructors.

#![forbid(unsafe_code)]

mod finite_model;
mod sat;

fn arguments() -> impl Iterator<Item = String> {
    std::env::args().skip(1)
}

fn main() {
    let mode = std::env::args().nth(1).expect("expected a certificate operation");
    match mode.as_str() {
        "ground" => finite_model::run(),
        "solve" => sat::trace_solver::run(),
        "trim" => sat::optimizer::trim(),
        "compile" => sat::compiler::run(),
        _ => panic!("unknown certificate operation {mode}"),
    }
}
