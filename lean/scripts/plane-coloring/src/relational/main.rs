//! Expand finite plane-coloring witnesses into instructions for the Lean proof constructors.

#![forbid(unsafe_code)]

mod band_claims;
mod geometry;
mod joins;
mod relational_algebra;
mod relational_rules;
mod sixfold;

fn arguments() -> impl Iterator<Item = String> {
    std::env::args().skip(1)
}

fn os_arguments() -> impl Iterator<Item = std::ffi::OsString> {
    std::env::args_os().skip(1)
}

fn main() {
    let mode = std::env::args().nth(1).expect("expected a certificate operation");
    match mode.as_str() {
        "atlas" => geometry::book::generate_atlas(),
        "band" => geometry::band::run(),
        "cut" => sixfold::run(),
        _ => panic!("unknown certificate operation {mode}"),
    }
}
