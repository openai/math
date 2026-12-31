"""Generate the sixfold and Band relational-algebra certificates."""

import shutil

from .common import INPUTS


def cut(task):
    task.unpack("sixfold-tiles.txt.xz", "tiles")
    task.unpack("cut-splits.txt.xz", "splits")
    out = task.output / "Sixfold"
    out.mkdir()
    task.rule("cut", "splits", "tiles", task.schemas / "cut", out)


def band(task):
    shutil.copy(task.local / "book", task.directory)
    schedule = (INPUTS / "band-schedule.txt").read_text().strip()
    (task.directory / "relations").mkdir()
    task.rule("band", "solve", schedule, "relations")
    (task.directory / "supports").mkdir(exist_ok=True)
    args = ("band", "relations", task.schemas / "band", "demand")
    task.rule(*args)
    task.rule(*args, task.output / "Band")
