"""Run a certificate compiler in a private scratch directory."""

from __future__ import annotations

import lzma
import os
import shutil
import subprocess
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
SRC = HERE / "src"
INPUTS = SRC / "inputs"


def environment(build):
    solver = str(build / "expand-resolution")
    env = {
        k: v for k, v in os.environ.items() if not k.startswith(("SAT_", "PYTHON", "FINITE_MODEL_"))
    }
    for name in ("MAKEFLAGS", "CARGO_MAKEFLAGS"):
        env.pop(name, None)
    env.update(
        FINITE_MODEL_GROUND=solver,
        FINITE_MODEL_SOLVER=solver,
        PYTHONHASHSEED="0",
        PYTHONNOUSERSITE="1",
        PYTHONDONTWRITEBYTECODE="1",
    )
    return env


@dataclass(frozen=True)
class Task:
    build: Path
    directory: Path
    output: Path
    tool: Path

    @property
    def local(self):
        return self.build / "local"

    @property
    def schemas(self):
        return self.build / "schemas"

    def run(self, *command, capture=False, **settings):
        log = self.directory / "log"
        with log.open("ab") as stream:
            result = subprocess.run(
                list(map(str, command)),
                cwd=self.directory,
                env=environment(self.build) | settings,
                stdout=subprocess.PIPE if capture else stream,
                stderr=stream,
            )
        if result.returncode != 0:
            with log.open(errors="replace") as stream:
                sys.stderr.writelines(deque(stream, 40))
            result.check_returncode()
        return result.stdout

    def rule(self, *args, **settings):
        return self.run(self.tool, *args, **settings)

    def solve(self, problem, *args, profile, drop=None):
        settings = {"SAT_PROFILE": profile, "PIPE_TABLE_DIR": str(self.local)}
        if drop is not None:
            settings["SAT_DROP"] = str(drop)
        self.run(sys.executable, "-sBS", SRC / "problems" / f"{problem}.py", *args, **settings)

    def unpack(self, name, destination):
        with lzma.open(INPUTS / name) as source, (self.directory / destination).open("wb") as f:
            shutil.copyfileobj(source, f)


def write_lines(file, lines):
    file.write_text("".join(line + "\n" for line in lines))
