# Finite checks for Beal's conjecture and primes of order three

Use a Linux terminal with Bash, GCC supporting C++17, OpenMP and
unsigned 128-bit integers, Python 3.10 or later, and coreutils.
The two main checks require no data downloads. The direct search log gives
the integer results from GCC 13.3.0 and Clang 18.1.3, in that order.
The full-number search log gives the results from GCC 13.3.0.
From this directory, run

```sh
sha256sum -c SHA256SUMS
bash replay.sh
```

The script builds in a new temporary directory. It compares the
integer output of each program with the recorded results. The worker
count for the larger check defaults to eight. To change it set
`OMP_NUM_THREADS` before invoking the script.

* **Section 2.** `direct/direct.cpp` implements the power search below
  \(2^{57}\). It uses exact integer arithmetic and standard C++17 only.
  Both operations together yield 425 hits, none coprime.
* **Section 7.** `exact/exact.cpp` tests full numbers. It generates
  products of powers and discards repetitions. Even the first product
  outside the range is less than \(3^7 2^{65}\), since a base increases
  by one or two. Two bit arrays can reject nonmembers. Every possible
  hit is checked by equality of 128-bit integers. The last line for each
  case records the sums of the two input coordinates modulo \(2^{64}\)
  for the sum hits and for the difference hits. There are no coprime hits
  among 36,322,495,092 pairs. The proof of Beal's conjecture uses only the
  smaller search in Section 2.

For two additional checks run `bash finite/replay.sh all gcc`.
The [supplementary notes](finite/README.md) explain the larger search
below \(2^{74}\), an independent verification of the bounded two-cube
case, and smaller Python checks. These programs do not verify the height
inequalities, the unrestricted results of Bruin, or the published
computations used for the Nagell–Ljunggren equation.
