"""Run one Lake build stage and atomically publish its outputs."""

import argparse
import os
import sys
import time
from contextlib import contextmanager
from fcntl import LOCK_EX, LOCK_NB, flock
from pathlib import Path
from tempfile import TemporaryDirectory


@contextmanager
def generation_slot(build):
    # Several Lake processes may request disjoint certificate families.
    workers = int(os.getenv("OAI_PLANE_COLORING_JOBS", "2"))
    if workers < 1:
        raise ValueError("OAI_PLANE_COLORING_JOBS must be positive")
    while True:
        for i in range(workers):
            with (build / f"worker-{i}.lock").open("a") as slot:
                try:
                    flock(slot, LOCK_EX | LOCK_NB)
                except BlockingIOError:
                    continue
                yield
                return
        time.sleep(0.25)


def main(stage, build):
    from driver.common import SRC, Task, write_lines

    build.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(SRC / "problems"))

    with generation_slot(build), TemporaryDirectory(prefix=stage + "-", dir=build) as tmp:
        scratch = Path(tmp)
        result = scratch / "result"
        if stage in ("relational", "resolution"):
            exe = result / f"expand-{stage}"
            exe.parent.mkdir(parents=True)
            Task(build, scratch, result, exe).run(
                "rustc",
                "--edition=2024",
                "-O",
                "-C",
                "overflow-checks=yes",
                SRC / stage / "main.rs",
                "-o",
                exe,
            )
        elif stage.startswith("modules-"):
            family = stage.removeprefix("modules-")
            if family in ("band", "cut"):
                from driver.relation_modules import generate
            else:
                from driver.finite_modules import generate

            generate(family, build / "certs", result / "lean")
        else:
            out = result / "certs"
            out.mkdir(parents=True)

            def task(program):
                return Task(build, scratch, out, build / f"expand-{program}")

            if stage == "atlases":
                from driver.atlases import atlases

                atlases(task("relational"), result / "local")
            elif stage in ("cut", "band"):
                from driver import relational

                getattr(relational, stage)(task("relational"))
            else:
                from driver.resolution import resolution

                resolution(task("resolution"), stage)

        files = sorted(p.relative_to(result) for p in result.rglob("*") if p.is_file())
        if not files:
            raise RuntimeError(f"{stage} produced no files")
        for name in files:
            destination = build / name
            destination.parent.mkdir(exist_ok=True, parents=True)
            (result / name).replace(destination)
        write_lines(scratch / "outputs", map(str, files))
        (scratch / "outputs").replace(build / f"{stage}.outputs")


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", help="Lake stage to build")
    parser.add_argument("build_dir", type=Path, help="directory for the stages' shared outputs")
    args = parser.parse_args()
    main(args.stage, args.build_dir.resolve())
