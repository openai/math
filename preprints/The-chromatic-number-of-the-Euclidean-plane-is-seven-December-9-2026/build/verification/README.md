# Computational supplement to *The chromatic number of the Euclidean plane is seven*

The paper’s Appendix **Reproducing the finite checks** explains how each assertion enters the proof. This directory contains the complete source and data for those checks. The manifest `original.sha256` identifies all 30 inputs, including `verify.sh` and the data file `spines`. No precompiled executables or generated tables are needed.

## Reproduce the computation

Use a clean Linux x86-64 environment with Bash, CPython, Rust and their standard libraries. The recorded replay used CPython 3.12.13 with the `fork` multiprocessing start method and rustc 1.95.0 for x86_64-unknown-linux-gnu. Use UTF-8, normal file and pipe access, and support for worker processes and threads. The computation requires no network access. A previous successful run had four cores and 16 GiB of memory available.

Start in a fresh writable copy of this directory. The script creates or replaces `solver`, `book` and `bandtest` in the current directory. Run the following commands in Bash.

```sh
sha256sum -c original.sha256 && env -u PYTHONOPTIMIZE bash verify.sh
```

Keep Python assertions enabled. The script fixes `PYTHONHASHSEED=0` and compiles both Rust programs with optimization and integer overflow checks enabled. All commands must complete without error. The script must print its final `OK`, and the exit status must be zero. The last progress line of the Band still leaves checks to run. An incomplete run gives no conclusion.

## Programs in execution order

| Program | Role in the paper |
| --- | --- |
| `solver.rs` | Builds the SAT engine and its checker. The Python client in `logic.py` communicates with the executable over pipes. |
| `sixfold.py` | Uses the geometric model in `fan.py` to exclude a sixfold point. |
| `pre.py` | Performs the finite tests for the Parity Theorem. |
| `score.py` | Runs the pipe census, enumerates and polishes square records, and writes `book`. This stage uses `regal.py`, `parts.py`, `spines`, `squares.py` and `polish.py`. |
| `lady.py` | Performs the Kings and Queen tests. |
| `bandtest.rs` | Builds and runs the Band computation. The executable reads `book`, checks that no live Voice has type P, and checks the remaining data in `knots.rs`. |
| `unit.py` | Performs the separate SAT test for the Quiet Lemma. |
| `ribbon.py` | Performs the ordinary propositional tests for the Ribbon Theorem. |

The only generated data passed from one stage to another are the contents of `book`. The checks in `lady.py` are mathematically needed for the Band even though they supply no file. The arguments establishing coverage of the tables and soundness of the exclusions are in the paper.

## Recorded runs

The replay transcript in `verification.log` includes the environment, command trace, progress reports, timing, final `OK` and exit status. It records 20 min 40.4 s of elapsed time. The post-run input checks and the SHA-256 digest of `book` are in `integrity.log`. To compare your own outputs after a successful run, use

```sh
sha256sum -c original.sha256
sha256sum book
```

The replay produced a 10,100,346-byte `book` with SHA-256 digest

```text
324bc7e6d775d54181056b4c941c84b30d8bca23332ea625edab9d39e11768bc
```

An earlier successful run with CPython 3.11.8 and rustc 1.85.1 produced the same digest. That run took about 41 minutes on an Intel Xeon Platinum 8488C. Approximate times were 9 minutes for Six, 2 for Parity, 16 for square enumeration and export, 1.3 for Kings and Queen, 10.5 for the Band and knot checks, and less than a minute each for the Quiet and Ribbon tests. Resource use and search order may vary. The output digest, progress counts and timings are for comparison only.
