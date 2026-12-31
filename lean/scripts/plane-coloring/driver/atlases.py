"""Expand witnesses to packed lookup tables and shared inputs for the searches."""

import json
from itertools import chain

from .pipe_witnesses import columns as pipe_columns
from .tables import frame_columns, query_tables, table_values, write_configurations


def atlases(task, local):
    from tile_columns import columns, pack, read

    def write(file, rows, width):
        header = width.to_bytes(4, "little") + len(rows).to_bytes(4, "little")
        file.write_bytes(header + pack(rows, width))

    book = task.output / "Book"
    write_configurations(task.directory / "book")
    task.rule("atlas", book)
    local.mkdir(parents=True)
    (task.directory / "book").replace(local / "book")

    frames = book / "Frames"
    frames.mkdir()
    for label, rows, width in chain(frame_columns(), pipe_columns()):
        write(frames / label, rows, width)
    tables = query_tables()
    tickets = tables["square-tickets"]
    retained = tickets["retained"]
    (frames / "retained").write_text(f"{retained}\n")
    hints = tickets["excluded"]
    if len(hints["rows"]) != len(tickets["rows"]) - retained:
        raise ValueError("expected one hint per excluded ticket")

    def write_table(label, table):
        rows = list(table_values(table))
        write(frames / label, rows, sum(n for _, n in table["columns"]))
        return rows

    write_table("ticket-exclusions", hints)
    for label, table in tables.items():
        rows = write_table(label, table)
        (local / f"{label}.json").write_text(json.dumps(rows))

    task.unpack("sixfold-tiles.txt.xz", "tiles")
    tile = task.output / "Tile"
    tile.mkdir()
    for label, rows, width in columns(list(read(task.directory / "tiles"))):
        write(tile / label, rows, width)
