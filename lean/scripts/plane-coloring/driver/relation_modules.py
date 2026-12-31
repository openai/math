"""Translate the dependencies between relational checks into Lean imports."""

import json
from pathlib import Path

from .modules import PLANE, write_module


def generate(family: str, certs: Path, source: Path) -> None:
    suffix, folder = {
        "band": ("Band.CertificateData", "Band"),
        "cut": ("Sixfold.Cut.Jobs", "Sixfold"),
    }[family]
    namespace = f"{PLANE}.{suffix}"
    manifest = certs / folder / "deps.json"
    graph = json.loads(manifest.read_text(encoding="utf-8"))
    count = graph["payloadCount"]
    predecessors = graph["predecessors"]
    if type(count) is not int or count < 0 or not isinstance(predecessors, list):
        raise ValueError(f"Invalid job counts in {manifest}")

    def check(name: str, imports: list[str], stage: str, i: int = 0) -> str:
        commands = f'set_option maxHeartbeats 0 in\nra_section {namespace} "{folder}" {stage} {i}'
        if stage == "payload":
            commands = "set_option Elab.async false in\n" + commands
        write_module(source, name, imports, commands)
        return name

    compiler = ["OAI.Tactic.RelationalAlgebra.Compiler.Compile"]
    parts = [check(f"{namespace}.Payloads.Part{i}", compiler, "payload", i) for i in range(count)]
    catalog = check(f"{namespace}.Catalog", parts or compiler, "catalog")
    jobs: list[str] = []
    used: set[str] = set()
    for i, row in enumerate(predecessors):
        if not isinstance(row, list) or any(type(j) is not int or not 0 <= j < i for j in row):
            raise ValueError(f"Expected predecessors of job {i} in {manifest}")
        # The types this job exports can refer to data from its predecessors,
        # so these imports must be public.
        imports = [jobs[j] for j in sorted(set(row))]
        name = f"{namespace}.Relations.Job{i}"
        jobs.append(check(name, imports or [catalog], "backend", i))
        used.update(imports)

    # The sinks collectively import every check in the graph.
    sinks = [job for job in jobs if job not in used]
    equations = check(f"{namespace}.ColumnEquations", sinks or [catalog], "columns")
    check(namespace, [equations], "scalar")
