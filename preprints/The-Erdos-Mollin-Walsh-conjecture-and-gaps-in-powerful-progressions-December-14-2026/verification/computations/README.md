# Computational supplement to *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*

OpenAI · December 14, 2026

Theorem 15.4 gives the height bounds for Theorem 1.1. Section 16 proves the reduction to two lattice searches and describes the computations for Proposition 16.1.

This directory contains the source code, data and verification programs for the finite arguments on powerful progressions. A positive integer is powerful if no prime divides it exactly once. We write `p || m` when the prime `p` divides `m` exactly once.

## Checking the recorded data

Run these commands from the directory containing this file. The checks use Python 3.10 or later with the standard library. The checksum command uses GNU Coreutils.

```sh
set -eu
sha256sum --check --quiet SHA256SUMS
sh check.sh
```

The checksum command checks the files against the manifest. The script verifies the recorded pairs and their prime witnesses, the partitions of the searches and the numerical bounds in the paper. It finishes with the message `All checks of the recorded data and numerical bounds passed.`

**Scope of the checks.** A prime witness rules out an individual candidate. Checking the partitions shows that the logs cover the prescribed indices. Completeness of the candidate lists still depends on the mathematical reductions and the execution of the enumeration programs. The commands under [Full computations](#full-computations) rerun both enumerations.

## Data and results

### Powerful pairs

The two lattice searches produce the raw records. The tables give the distinct pairs and additional prime witnesses. The searches are independent of the earlier lists of pairs cited in Section 1.

For each step `d`, the search lists powerful pairs `n, n+d` with `n > d`. Write `n = a²b³` with `b` squarefree. The search bounds exceed the respective analytic cutoffs of `2^112.15` and `2^127.35`.

| Step | Parity condition | Upper bound for nb³ | Hits | Distinct pairs | Data |
|---|---|---|---:|---:|---|
| 1 | 4 divides n | 2^114 | 137 | 46 | [Table](verify/pairs.tsv) and [raw records](verify/pairs-raw.txt) |
| 2 | n odd | 3 · 2^126 | 43 | 15 | [Table](step2/pairs.json) and [raw records](step2/hits.txt) |

- [verify_table.py](verify/verify_table.py) checks the columns `n, a, b, c, d, p, hits` of the first table. Here `d` in the file denotes the squarefree factor in `n+1 = c²d³`. The program checks `p || n−1` and compares all multiplicities with the raw records. [log_check.py](verify/log_check.py) compares the [GCC](verify/gcc.log) and [Clang](verify/clang.log) counts on all 109 blocks of the unmodified program.
- [verify.py](step2/verify.py) checks the rows `b, n, y, d, p` of the second table, with `n+2 = y²d³` and `p || n−2`. It verifies that the [2,198 job logs](step2/logs/) cover the lattice parameter ranges and every required residue class. It checks the merged list with multiplicities and compares the distinct pairs with the table.

The tests use Lucas’s criterion and Pratt’s recursive certificates as in Section 16.5. Primality is proved by trial division or recursively by checking the complete factorization of `p−1` and a residue of multiplicative order `p−1` modulo `p`. The certificates for step one are in [primes.json](verify/primes.json). The step-two table includes its own certificates.

### Numerical bounds

[progression_constants.py](verify/progression_constants.py) uses rational enclosures to check the numerical estimates for both frequency intervals in Section 15. It compares the bounds in Theorem 15.4 with the search limits by taking twentieth powers. Integer comparisons verify both sixth-root bounds and the ranges of the lattice parameter `a`.

## Full computations

The runs used x86-64 Linux, GCC 13.3 and Clang 18.1 with GNU C++17, 64-bit `long` and 128-bit integer support. Use Python 3.11 or later for the full set of commands. Keep both Python and C++ assertions enabled.

For an automatic replay, run `sh replay.sh` from this directory. It performs the setup and both full computations below, then checks the outputs. It retains the new logs in the printed temporary directory.

For a manual replay run the setup once, then run the desired blocks in the same shell from this directory. They write to a temporary copy whose location the setup prints. Keep the compiler versions, source digests, commands and exit statuses with the logs of a new run. A fresh step-two run needs an empty or absent `logs` directory because the driver reuses existing job logs. The setup deliberately omits that directory.

```sh
set -eu
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
echo "$work"
cp -R verify "$work/"
mkdir "$work/step2"
cp step2/step2.cpp step2/run.py step2/verify.py step2/pairs.json step2/small.py "$work/step2/"
chmod -R u+w "$work/verify" "$work/step2"
```

### Steps one and two

The two compiler runs for step one use 16 workers each. The argument to each `run.py` sets its worker count. The first driver compares a GCC build with undefined-behavior checks against a Clang build that prints each hit. Both smaller comparisons enumerate the pairs directly through `nb³ ≤ 2^42`, giving [11](verify/direct-check.log) and [5](step2/small.log) distinct pairs respectively.

```sh
(
  cd "$work/verify"
  python3 gcc_run.py > gcc.log
  python3 clang_run.py > clang.log
  python3 run.py 16 > paired.log
  python3 verify_table.py
  python3 log_check.py
  python3 direct_check.py > direct-check.log
)
cmp "$work/verify/pairs-raw.txt" verify/pairs-raw.txt
(
  cd "$work/step2"
  python3 run.py 16
  python3 verify.py
  python3 small.py > small.log
)
cmp "$work/step2/hits.txt" step2/hits.txt
diff -qr "$work/step2/logs" step2/logs
cmp "$work/verify/record.cpp" verify/record.cpp
cmp "$work/verify/direct-check.log" verify/direct-check.log
cmp "$work/step2/small.log" step2/small.log
```

Optional regeneration of the witness tables uses SymPy to find factorizations. The verifiers check the results with standard Python. The following block assumes that the two enumeration commands above have finished in the same working copy. In particular, it needs step2/hits.txt and step2/logs.

To regenerate witnesses from the saved evidence alone, use a separate working directory instead. Run the setup again, then copy the saved data with `cp -R step2/hits.txt step2/logs "$work/step2/"` and make this copy writable with `chmod -R u+w "$work/step2"`. Use this directory only for witness generation. The step-two driver would reuse the saved logs.

```sh
cp step2/generate.py "$work/step2/"
(
  cd "$work/step2"
  python3 generate.py
  python3 verify.py
)
(
  cd "$work/verify"
  python3 make_table.py
  python3 verify_table.py
)
```
