//! Trim reverse-unit-propagation proofs to the clauses needed to derive the outputs.

mod build;
mod context;
mod cut;
mod db;
mod file;
mod inline;
mod local;
mod oracle;
mod up;
mod window;

/// A pass consumes a proof with its input and query clauses reindexed.
enum Pass {
    Clean,
    Cut(u32),
    Inline,
    Probe,
}

pub(crate) fn trim() {
    let args = crate::arguments().skip(1).collect::<Vec<_>>();
    let [list, out] = args.as_slice() else { panic!("expected trace index and output path") };
    let index = std::fs::read_to_string(list).unwrap();
    let files = index
        .lines()
        .map(|pair| pair.split_once(' ').expect("expected trace and clause-map paths"));
    let mut db = file::read(files);

    use Pass::*;
    let passes =
        [Clean, Cut(1), Inline, Probe, Inline, Cut(2), Inline, Probe, Inline, Probe, Inline, Clean];
    for pass in passes {
        db = match pass {
            Clean => build::clean(db),
            Cut(width) => cut::run(db, width),
            Inline => inline::inline(db),
            Probe => window::run(db, window::DEFAULT_BATCH),
        };
    }
    db.check();
    file::write(out, &db);
}
