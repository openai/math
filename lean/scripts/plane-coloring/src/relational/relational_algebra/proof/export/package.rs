//! Write each checked section to its own file.

use super::*;
use std::{collections::BTreeSet, fs, io};

impl ExportConfig {
    pub(super) fn section(
        &self,
        stage: &str,
        job: usize,
        body: impl FnOnce(&mut Sink),
    ) -> io::Result<()> {
        let dir = self.directory.join(stage);
        fs::create_dir_all(&dir)?;
        Sink::write(fs::File::create(dir.join(job.to_string()))?, body)
    }
}

/// Backend jobs that saved the columns loaded by this job, as a JSON array.
fn predecessors(job: &partition::Job) -> String {
    let producers: BTreeSet<usize> = job
        .columns
        .iter()
        .filter_map(|(_, mode)| match mode {
            partition::Mode::Load(i) => Some(*i),
            _ => None,
        })
        .collect();
    let ids = producers.iter().map(usize::to_string).collect::<Vec<_>>().join(",");
    format!("[{ids}]")
}

impl Compiled {
    pub fn write(&self, cfg: &ExportConfig) -> io::Result<()> {
        let layout = Layout::new(self, &cfg.backend);
        let partition = self.partition(&cfg.backend);
        let mut payload = Payload::new(&partition);
        let mut dependencies = Vec::with_capacity(partition.jobs.len());
        for (i, job) in partition.jobs.into_iter().enumerate() {
            dependencies.push(predecessors(&job));
            cfg.section("backend", i, |out| job.emit(out, &layout, &cfg.backend))?;
        }
        cfg.section("columns", 0, |out| self.columns(out, &layout))?;
        cfg.section("scalar", 0, |out| self.scalar(out, &layout))?;
        cfg.section("catalog", 0, |out| layout.emit(out, &self.cols, &mut payload))?;
        let payload_count = payload.emit(cfg)?;

        let predecessors = dependencies.join(",");
        fs::write(
            cfg.directory.join("deps.json"),
            format!("{{\"predecessors\":[{predecessors}],\"payloadCount\":{payload_count}}}\n"),
        )
    }
}
