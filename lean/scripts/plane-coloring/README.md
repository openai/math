# Finite checks for the chromatic number of the plane

The proof uses finite checks to rule out a hypothetical proper six-coloring.
For example, the sixfold argument needs to know that **every** local wheel
configuration is covered by a tile. The generator produces both the tile atlas
and a certificate of that coverage.

## Building

Use a 64-bit Unix-like system with the pinned [Lean toolchain](../../lean-toolchain),
Python 3.11 or later with `lzma` support, and `rustc` 1.91 or later.

The examples limit parallelism to reduce memory use. For a machine with
more RAM, see [higher concurrency](#higher-concurrency).

Run the following from `lean/`.

```sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export OAI_PLANE_COLORING_JOBS="${OAI_PLANE_COLORING_JOBS:-1}"
lake build +OAI.Geometry.PlaneColoring.Erdos508
```

Building [the theorem](../../OAI/Geometry/PlaneColoring/Erdos508.lean) generates
the finite certificates and the Lean modules that check them. Lake writes
these files under `.lake/build/plane-coloring`.
To run the certificate build target separately, use
`lake build planeColoringCertificates`.

The generator uses the Python and Rust standard libraries.
When `OAI_PLANE_COLORING_JOBS` is unset, the generator itself defaults to two workers.

## Checking the theorem

With a current [con-leche](https://github.com/leanprover/con-leche) on
`PATH`, run the following from `lean/`. It builds the proof,
compiles the challenge with only the dependency libraries on Lean's import
path, and compares the theorem in verified mode.

```bash
(
  set -euo pipefail
  unset LEAN_PATH
  cd -P .
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
  export OAI_PLANE_COLORING_JOBS="${OAI_PLANE_COLORING_JOBS:-1}"
  lake build +OAI.Geometry.PlaneColoring.Erdos508

  lib="$PWD/.lake/build/lib/lean"
  paths=$(lake env printenv LEAN_PATH)
  deps=$(tr ':' '\n' <<< "$paths" | grep -vxF "$lib" | paste -sd: -)
  if [[ "$deps" == "$paths" ]]; then
    echo "Could not exclude $lib from the trusted import path." >&2
    exit 1
  fi
  trusted=$(mktemp -d)
  trap 'rm -r -- "$trusted"' EXIT
  module=ComparatorChallenges/PlaneColoring
  mkdir -p "$trusted/ComparatorChallenges"
  LEAN_PATH="$deps" lean -DautoImplicit=false -o "$trusted/$module.olean" "$module.lean"

  GLIBC_TUNABLES=glibc.malloc.mmap_max=0 \
    con-leche --verified --olean --compare --jobs="${CHECK_JOBS:-2}" --progress=30s \
    --trusted-search-path="$trusted:$deps" --search-path="$lib" \
    --constant=Erdos508.HadwigerNelsonProblem \
    -- ComparatorChallenges.PlaneColoring OAI.Geometry.PlaneColoring.Erdos508
)
```

The `GLIBC_TUNABLES` setting controls allocation on systems that use glibc.

### Higher concurrency

The examples use four Lean threads, one certificate generation worker, and
two checker workers. To run more jobs in parallel, set the following
variables in the same shell before building or checking.

```bash
export LEAN_NUM_THREADS=36 OAI_PLANE_COLORING_JOBS=2 CHECK_JOBS=24
```

## Following a witness

A *frame* specifies a relabeling of the six colors and an orientation. A
*square ticket* records the corners reached from a given point. When two
corners are linked, the ticket specifies a pivot edge called the *spine*.
The same square can have several tickets.

To inspect the first pipe in local type 0, run this in the generator directory.

```sh
python3 - <<'PY'
import json
import lzma

with lzma.open("src/inputs/local-witnesses.json.xz", "rt") as f:
    data = json.load(f)
pipe = dict(zip(data["pipeColumns"], data["types"][0]["pipes"][0]))
print(pipe["leftPalette"], pipe["rightPalette"])
print(dict(zip(data["continuationColumns"], pipe["continuation"])))
PY
```

The palettes are `16` and `32`, the singletons {4} and {5}. The continuation
leads to pipe 16 of type 0 in frame 152. Its spent-token mask is `8 = 2³`,
which marks the pair with palette mask `3`, namely {0, 1}. A pipe without a
continuation has `null` in that field.

[Ticket.square](../../OAI/Geometry/PlaneColoring/Pipes/Ticket.lean) expands a
ticket by following such continuations. The [generator](src/relational/geometry/configuration.rs)
does the same calculation, choosing the least frame at the opposite corner
in orientation and then permutation order. This lets it reconstruct the square
atlas from the retained tickets. After the retained prefix, each ticket
has an [exclusion query](../../OAI/Geometry/PlaneColoring/Pipes/Polish/ExclusionQueries.lean).
The fields of that query are in `squareTickets.excluded` in the same JSON file.

[Book.AtlasProof](../../OAI/Geometry/PlaneColoring/Book/AtlasProof)
checks the atlas and its correspondence with the tickets.

The `squareTickets.retained` value separates the tickets into two lists.
Each row of `squareTickets.excluded` identifies the corner and frame used
to rule out the corresponding ticket in the second list.
[`Polish.target`](../../OAI/Geometry/PlaneColoring/Pipes/Polish.lean)
constructs the query that Lean checks.

The [pipe indexer](driver/pipe_witnesses.py) orders valid pipes by their
configuration keys and computes their received tokens and pivot orientations.
Among quiet pipes of a given type, a four-bit [tone](../../OAI/Geometry/PlaneColoring/Angular/Tone.lean)
uniquely identifies the pipe.

## Where to find each check

[ExportPlaneColoring.lean](ExportPlaneColoring.lean) reads the rules and
queries from the Lean definitions. Two Rust programs produce certificates.

| Question | Generator | Lean check |
| --- | --- | --- |
| Do the local rules imply the ribbon, palette, parity, pipe, and tile queries? | [Grounding and resolution](src/resolution) with the [problem encodings](src/problems) | [Finite-model checker](../../OAI/Tactic/FiniteModel/Certificate.lean) |
| Does each case of the sixfold cut admit an exclusion? | [Case analysis](src/relational/sixfold) | [Sixfold cut](../../OAI/Geometry/PlaneColoring/Sixfold/Cut) |
| Can the local choices persist along a band of squares? | [Propagation of constraints](src/relational/geometry/band) | [Band argument](../../OAI/Geometry/PlaneColoring/Band/KnotsFromBand.lean) |

For the band, a *support* for a choice is a compatible choice at a neighbor.
Deleting a choice can leave others without support. The generator records
the reasons for each deletion and traces back the reasons needed to prove
the final obstruction.

## Inspecting a check

The build directory has three places to look.

| Directory | Contents |
| --- | --- |
| `schemas` | The finite problems exported from the Lean definitions |
| `certs` | Tables, SAT steps, and relation derivations |
| `lean` | The Lean modules Lake can check in parallel |

For example, the parity certificate contains entailment jobs. To see exactly
what Lean checks for the first one, run this from `lean/`.

```sh
cd .lake/build/plane-coloring/lean/OAI/Geometry/PlaneColoring
cat Parity/Verified/Jobs/Entailment0.lean
```

The command `#check_sat_jobs [0]` uses the certificate introduced by
[Parity.Verified.Setup](../../OAI/Geometry/PlaneColoring/Parity/Verified/Setup.lean).
[Parity.Verified](../../OAI/Geometry/PlaneColoring/Parity/Verified.lean)
combines the results of the jobs to prove the implication from `Rules` to
`Query`.

For a band relation, the check in `Relations/Job2.lean` is

```lean
ra_section OAI.Geometry.PlaneColoring.Band.CertificateData "Band" backend 2
```

This [command](../../OAI/Tactic/RelationalAlgebra/Compiler/Compile.lean)
reads `certs/Band/backend/2` and proves column equations. If it uses a
column proved by another job, this module publicly imports that job.
[Band.Certificate](../../OAI/Geometry/PlaneColoring/Band/Certificate.lean)
instantiates the geometric rules with the checked relations.

Building the theorem generates these modules automatically. To query or link
an internal job library directly, first run `lake build planeColoringCertificates`.
A `lake clean` removes the generated sources along with the other build products.

## Other witness files

| File in [src/inputs](src/inputs) | Contents |
| --- | --- |
| `sixfold-tiles.txt.xz` | One row per tile. Hexadecimal masks specify required and absent letters, ordinary and regular flags, then words and supply bans for each half. |
| `cut-splits.txt.xz` | A case tree specifying the mark to split on or the exclusion to use at a leaf. |
| `square-clauses.txt.xz` | One bit per grounded clause, grouped by angular gap. Set bits select the premises used in the resolution proof. |
| `band-schedule.txt` | Operations on supports. For example, `arc-consistency` removes choices with no support and `intersect-supports` requires a common supporting row. |

The [table encoder](driver/atlases.py) writes a file for each lookup table.
The [Lean reader](../../OAI/Tactic/SIMD/PackedTable.lean) checks its row width
against the Lean type and its length against the row count.

The Lean checkers build proof terms for the enumerations, resolution steps,
and relational deductions. Those terms prove propositions about the original
Lean rule systems, which the geometric arguments then apply.
