//! Replay all targets of a job together. The backward pass visits claim batches
//! in decreasing rank, so it collects every target before dispatching the job.
//! In the subsequent proof pass, a cached result can be reused when the set
//! of targets is unchanged. The cache lives only for this certificate build.

use super::*;
use std::{
    collections::btree_map::Entry,
    path::{Path, PathBuf},
};
use std::{
    fs::{self, File},
    io::{BufReader, BufWriter, Read, Write},
};

pub(in super::super) type Batch = BTreeMap<u32, Targets>;

#[derive(Default, PartialEq)]
pub(in super::super) struct Targets {
    cols: [Option<Column>; Pred::TARGET.len()],
}

dump_impl!(Targets, cols);

impl Targets {
    pub fn push(&mut self, pred: Pred, key: Bv) {
        let i = Pred::TARGET.iter().position(|&p| p == pred).unwrap();
        self.cols[i].get_or_insert_with(|| Column::new(key.w())).push(&key);
    }

    fn normalize(&mut self) {
        for c in self.cols.iter_mut().flatten() {
            if (1..c.len()).all(|i| c.cmp_at(i - 1, i).is_lt()) {
                continue;
            }
            let mut ix = c.argsort();
            ix.dedup_by(|i, j| c.cmp_at(*i, *j).is_eq());
            *c = c.select(&ix);
        }
    }

    fn to_vec(&self) -> Vec<Target> {
        let mut xs = vec![];
        for (p, opt) in Pred::TARGET.into_iter().zip(&self.cols) {
            if let Some(c) = opt {
                xs.extend(c.iter().map(|x| (p, x)));
            }
        }
        xs
    }
}

impl<T> Logs<T> {
    fn map_tasks<U>(self, f: impl FnOnce(T) -> U) -> Logs<U> {
        let Logs { skip, rows, tasks, counts, rwl, root } = self;
        Logs { skip, rows, tasks: f(tasks), counts, rwl, root }
    }
}

impl Logs {
    fn append(&mut self, other: Self) {
        let Logs { skip, rows, tasks, counts, rwl, root } = other;
        assert!(self.skip || !skip);
        self.tasks.extend(tasks);
        for (why, n) in counts {
            *self.counts.entry(why).or_default() += n;
        }
        self.rwl.extend(rwl);
        self.root.extend(root);

        for (why, log) in rows {
            if self.skip && !matches!(why, Why::Prior(_)) {
                continue;
            }
            match self.rows.entry(why) {
                Entry::Vacant(e) => {
                    e.insert(log);
                }
                Entry::Occupied(e) => {
                    let dst = e.into_mut();
                    dst.key.append(&log.key);
                    dst.rank.extend(log.rank);
                    dst.payload.append(&log.payload);
                }
            }
        }
    }
}

/// Chunks for limiting memory; worker results concatenated deterministically.
type Work = Vec<(u32, Targets)>;

fn process(archive: &dyn Archive, layout: &Layout, stamp: Stamp, sub: &Work, skip: bool) -> Logs {
    let fields = Fields {
        death: layout.death.as_ref().map(|v| v.1.as_slice()),
        node: layout.node,
        symbol: layout.symbol,
        mark: layout.mark,
    };

    // Apart from serialization of boundary tasks (which can include
    // reference-counted Bvs), send the output as is. Keep matcher
    // and RA on the main thread.
    let parts = par(
        &mut vec![(); sub.len()],
        || (),
        |_, i, _| {
            let (job, targets) = &sub[i];
            let mut out = Logs { skip, ..Default::default() };
            let mut called = false;
            archive.replay(&[*job], &mut |j, data| {
                assert_eq!(*job, j);
                assert!(!called);
                called = true;
                one(archive, &fields, stamp, j, &targets.to_vec(), data, &mut out);
            });
            assert!(called);
            out.root.sort_unstable();
            out.root.dedup();
            out.map_tasks(|ts| {
                let mut buf = vec![];
                ts.dump(&mut buf);
                buf
            })
        },
    );

    let mut out = Logs { skip, ..Default::default() };
    for part in parts {
        out.append(part.map_tasks(|buf| Dump::undump(&mut buf.as_slice())));
    }

    if let Some(m) = &layout.matcher {
        m.handle(fields.death.unwrap(), &mut out, 0);
    }
    out
}

fn read(path: &Path, want: &Work) -> Option<Logs> {
    if !path.try_exists().unwrap() {
        return None;
    }

    let mut r = BufReader::with_capacity(1 << 20, File::open(path).unwrap());
    if &Work::undump(&mut r) != want {
        return None;
    }
    let logs = Logs::undump(&mut r);
    assert_eq!(r.read(&mut [0]).unwrap(), 0);
    Some(logs)
}

fn write(path: &Path, want: &Work, logs: &Logs) {
    let tmp = path.with_extension("tmp");
    // Don't pick up a partial entry when resuming in case of a crash.
    {
        let mut w = BufWriter::with_capacity(1 << 20, File::create(&tmp).unwrap());
        want.dump(&mut w);
        logs.dump(&mut w);
        w.flush().unwrap();
    }
    fs::rename(tmp, path).unwrap();
}

/// Batch of demands of the same stamp.
pub(in super::super) fn batch(
    archive: &dyn Archive,
    layout: &Layout,
    tasks: Batch,
    sink: &mut Logs,
) {
    let Some(&first) = tasks.keys().next() else {
        return;
    };
    let stamp = archive.stamp(first);
    assert!(tasks.keys().all(|&j| archive.stamp(j) == stamp));

    let dir = PathBuf::from("supports");
    let prefix = if layout.node { "N" } else { "E" };
    let mut iter = tasks.into_iter();
    let blocks = iter.len().div_ceil(CHUNK);
    let mut hits = 0;

    const CHUNK: usize = 512;
    for i in 0..blocks {
        let mut sub: Work = iter.by_ref().take(CHUNK).collect();
        for (_, targets) in &mut sub {
            targets.normalize();
        }

        let mut part = {
            let path = dir.join(format!("replay-{prefix}-{stamp}-{i}.bin"));
            if let Some(saved) = read(&path, &sub) {
                hits += 1;
                saved
            } else {
                let fresh = process(archive, layout, stamp, &sub, false);
                write(&path, &sub, &fresh);
                fresh
            }
        };

        // Compact: no use for external-only demands.
        if !sink.skip {
            part.rwl = vec![];
            part.root = vec![];
        }
        sink.append(part);
    }
    eprintln!("spool {prefix} {stamp}: {hits}/{blocks} replay hits");
}
