"""Write Lean modules for independently verifiable jobs."""

from collections.abc import Iterable
from pathlib import Path

PLANE = "OAI.Geometry.PlaneColoring"


def write_module(source: Path, name: str, imports: Iterable[str], commands: str = "") -> None:
    parts = name.split(".")
    if not all(part.isidentifier() for part in parts):
        raise ValueError(f"invalid module name {name}")
    path = source.joinpath(*parts).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    header = "\n".join(f"public import {mod}" for mod in imports)
    text = "\n\n".join(filter(None, ["module", header, commands.strip()]))
    path.write_text(text + "\n", encoding="utf-8")
