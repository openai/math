"""Split grounding and SAT checks according to the finite-model manifest."""

import json
from pathlib import Path

from .modules import PLANE, write_module


def generate(family: str, certs: Path, source: Path) -> None:
    group, namespace = {
        "tiles": ("Tile", "Sixfold.TileVerified"),
        "parity": ("Parity", "Parity.Verified"),
        "pipe-squares": ("PipeRaw", "Pipes.CertRaw"),
    }[family]
    path = certs / "FiniteModel" / group / "manifest.json"
    jobs = json.loads(path.read_text(encoding="utf-8"))
    namespace = f"{PLANE}.{namespace}"
    setup = f"{namespace}.Setup"
    imports = []
    for key, stage, check in [
        ("groundingJobs", "Grounding", "check_grounding_jobs"),
        ("satCheckJobs", "Entailment", "check_sat_jobs"),
    ]:
        count = jobs[key]
        if type(count) is not int or count < 0:
            raise ValueError(f"expected a nonnegative {key} count in {path}")
        for i in range(count):
            name = f"{namespace}.Jobs.{stage}{i}"
            commands = (
                f"public section\n\nnamespace {namespace}\n\n#{check} [{i}]\n\nend {namespace}"
            )
            write_module(source, name, [setup], commands)
            imports.append(name)
    write_module(source, f"{namespace}.Jobs", imports or [setup])
