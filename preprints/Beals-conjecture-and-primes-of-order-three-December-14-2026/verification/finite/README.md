# Independent finite checks for Beal's conjecture

Both supplementary searches returned **zero primitive solutions**. The paper's finite computation uses the smaller bound $2^{57}$ and is reproduced in [direct.cpp](../direct/direct.cpp). The first search here extends that check to $2^{74}$ by a different algorithm. The second checks the two-cube case after the Eisenstein height inequality, using a wider range than required. Neither program calls an external database, assumes Fermat's Last Theorem or uses floating point.

| Program | Domain checked | Results |
| --- | --- | --- |
| [check.cpp](check.cpp) | Positive $A+B=C<2^{74}$, assigned exponents at least three, at most one assigned three | 934 exact matches across overlapping tests, all imprimitive |
| [cubes.cpp](cubes.cpp) | Signed $x^3+y^3=z^k>0$ after the factorization and norm bound below, $4\le k\le40$ | 22,493 matches with $xy\ne0$, all imprimitive |

These calculations do not establish either height inequality. The first checks a subset of [Sikora's reported range](https://arxiv.org/pdf/2410.21552v1#page=2), independently of his computation. The second uses a bound on an Eisenstein factor. It does not reproduce [Chen and Siksek's Theorem 2](https://samirsiksek.github.io/siksek.github.io/papers/qr8.pdf#page=3), which covers $3\le k\le10^9$ without a height restriction. The signature $(3,3,3)$ lies outside both searches.

## Replay

Run in this directory with a C++17 compiler supporting `unsigned __int128`, Python 3.10 or later and Unix tools including `sha256sum`, `mktemp` and `cmp`. The GCC build uses OpenMP with at most four threads for the first search. The Clang build runs serially with undefined-behavior traps. Each replay command writes to a fresh `replay.*` directory and compares the new logs byte for byte with those here.

```sh
sha256sum -c SHA256SUMS
sh replay.sh powers gcc
sh replay.sh cubes gcc
sh replay.sh all clang
```

The initial runs used GCC 13.3.0, Clang 18.1.3 and Python 3.12.13 on x86-64 Linux. GCC took about 11 seconds for the power sums and 5 seconds for the two cubes. The corresponding serial Clang runs took 79 and 7 seconds. Both compilers produced identical full logs for each source. Any primitive solution causes the relevant program to print the values and exit with failure.

The searches are independently reproducible. Each executable also accepts a smaller bit bound as its sole argument. For `check.cpp` the argument bounds the largest powered value. For `cubes.cpp` it bounds the norm of the corrected factor. In both cases the upper limit is an excluded power of two.

## 1. At most one assigned exponent equal to three

Let $L=2^{74}$ and let $F$ contain $1$ and all $b^k<L$ with $b\ge2$ and $4\le k\le73$. A higher exponent on a nonunit would violate the bound. Including $1$ once covers all its presentations. Generate powers in order of exponent, sort and remove duplicates. Put $R=F\setminus\{b^4:b\ge1\}$.

* With one assigned three, the other two values lie in $F$. Their sum or their absolute difference is the cube, according to its position.
* With no assigned three, all values lie in $F$. If any is a fourth power, take the other two and test their sum and absolute difference for a fourth power.
* In the remaining case all three values lie in $R$. Test sums of two elements of $R$ for membership in $R$.

This covers alternative exponent presentations, including sixth powers, and all rearrangements of a signed three-term relation with nonzero terms. The absolute difference must be positive and the sum must be below $L$. In either operation the three terms have common gcd equal to the gcd of the chosen pair. A prime divides a power precisely when it divides its base.

### Enumeration and filters

Each pass visits all unordered pairs with repetition. Group the values by residue modulo the first modulus $q$. Use every pair of groups with indices $a\le b$. Take the full Cartesian product for $a<b$ and the upper triangle including the diagonal for $a=b$. The program counts the size of each block even when the first filter rejects it, and checks the total against $n(n+1)/2$.

For a target exponent $e=3,4$, form a table of $u^e\bmod m$ for every $0\le u<m$. For target $R$ mark the residues of all members of $R$. The sum table is periodically extended to $2m$ entries. The difference table marks both signs of every allowed residue, so the unknown order of the input values cannot cause a rejection. Use the first modulus on groups, the other two on individual pairs. No distribution or independence assumption enters the filtering. Every surviving value is checked exactly by binary search in $R$ or by finding the least positive base whose third or fourth power is at least the candidate.

| Target | Moduli in order | Input pairs | Exact tests after filters and bounds | Matches by sum | Matches by difference | Primitive |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cube | 15,561 · 49,321 · 298,351 | 82,549,393,326 | 11,019,572 | 162 | 228 | 0 |
| Fourth power | 17,680 · 43,993 · 236,009 | 82,549,393,326 | 19,509,310 | 166 | 310 | 0 |
| $R$ | 257 · 499,979 · 499,973 | 633,555,406 | 2,988,241 | 68 | — | 0 |

The counts of matches are counts of tests. A single identity can appear in several tests. The full input counts are $|F|=406\,323$ and $|R|=35\,596$. The [GCC log](gcc-74.log) and [Clang log](clang-74.log) also record the numbers admitted by the first filter for each operation.

### Arithmetic and cross-checks

The first rejected base for any exponent is at most $2^{19}$. Each generation step multiplies a number below $2^{74}$ by at most $2^{19}$. Pair sums are below $2^{75}$. For the exact root test the upper endpoint $2^{25}$ has cube $2^{75}$ and fourth power $2^{100}$. All these operations fit in unsigned 128 bits. Moduli and their doubled indices fit in signed 32 bits, and all counters fit in 64 bits.

[The independent Python checks](crosscheck.py) regenerate $F$ by increasing base and verify both cardinalities a second way. For each nonunit, its largest exponent is the gcd of its prime orders. The number $g(d)$ with largest exponent exactly $d$ satisfies
\[
 g(d)=\lfloor (L-1)^{1/d}\rfloor-1-\sum_{r\ge2,\ rd\le73}g(rd).
\]
Descending through $d=73,\ldots,4$ gives $|F|=1+\sum g(d)$ and $|R|=\sum_{4\nmid d}g(d)$ over that range. At thirteen smaller limits up to $2^{41}$, direct Python searches without residue filters reproduce all pair and equality counts. See [crosscheck.log](crosscheck.log). At $2^{74}$ the Python checks compare the two input cardinalities with the C++ log. The full pair search uses the C++ implementation under both compilers.

## 2. Two assigned exponents equal to three

Write $x^3+y^3=z^k>0$, where $x,y$ are nonzero, signed and coprime. In $\mathbf Z[\zeta]$, with $\zeta^2+\zeta+1=0$ and $\rho=1+2\zeta$, set
\[
 S=x+y,\quad \beta=\zeta x+\zeta^2y,\quad
 Q=N\beta=x^2-xy+y^2,\quad j=\mathbf1_{3\mid S}.
\]
Then $SQ=z^k$, $S=-\operatorname{Tr}(\beta)>0$. The paper proves $|\beta/\rho^j|<e^{37.54}<2^{55}$ and $k\le38$ for $k\ge4$. This search uses the weaker bound $|\beta/\rho^j|<2^{56}$.

### Why a bounded root suffices

Away from $\rho$, no prime of the Eisenstein ring divides two of $S,\beta,\bar\beta$. Indeed any two of these linear forms have determinant a unit times $\rho$, so such a prime would divide $x$ and $y$. At $\rho$ we have $\beta=\zeta S-\rho y$. If $3\mid S$, then $3\nmid y$ and the two summands have orders at least two and exactly one. Otherwise $\beta$ is a unit at $\rho$. Thus every positive prime order in $\beta/\rho^j$ is a multiple of $k$. Unique factorization in the Euclidean Eisenstein ring gives
\[
 \beta=u\rho^j\alpha^k,\qquad
 N(\alpha)^k<2^{112},\qquad Q=3^jN(\alpha)^k
\]
for a unit $u$. Consequently $3^j S=(z/N(\alpha))^k$ is an integer $k$th power, since a rational number whose positive integer power is integral is integral. Conversely, this trace condition gives a $k$th power for $SQ$ in the enumeration.

The range $4\le k\le40$ includes every possibility under these inputs. If $N(\alpha)=1$, then $0<3^jS\le6\sqrt3<16$ forces $3^j S=1$. Hence $S=Q=1$ and $3xy=S^2-Q=0$. Otherwise a rational prime $\ell$ dividing $N(\alpha)$ differs from three since $\beta/\rho^j$ is a unit at $\rho$. It divides $Q$ and cannot divide $y$ or $S$, by coprimality and $Q=S^2-3xy$. Then $-x/y$ has order three modulo $\ell$, giving $\ell\ge7$. In fact $7^k<2^{112}<7^{40}$ gives $k\le39$. The program includes 40 as an extra check and covers every intermediate exponent.

### Enumeration, signs and units

Multiplication by units rotates the complex plane by multiples of $\pi/3$. Conjugation reflects across the real axis, swaps $x,y$ and replaces $\rho$ by $-\rho$. The change of unit can be absorbed into $u$. Therefore every solution has a representative $\alpha=a+b\zeta$ with argument in $[0,\pi/6]$. This closed sector is exactly $a\ge2b\ge0$ away from the origin. For $m=\lfloor(2^{112}-1)^{1/k}\rfloor$ the loop uses
\[
 3b^2\le m,\qquad a\ge\max(1,2b),\qquad a^2-ab+b^2\le m.
\]
The norm increases with $a$ on this interval and has value $3b^2$ at $a=2b$. This proves the loop bounds, including the boundary rays.

For both $j=0,1$, rotate $\rho^j\alpha^k$ by $1,\zeta,\zeta^2$. If the result is $c+d\zeta$, take $x=d-c$, $y=-c$. Among opposite units, exactly one gives $x+y>0$ unless $x+y=0$, which can never yield the required positive right side. This accounts for all six units, with either sign of each cube base. Test $3^j(x+y)$ for exact membership in the list of positive $k$th powers below $2^{60}$, using residues modulo $17\,680$ to discard impossible values. Record the matches, remove $xy=0$, then test $\gcd(x,y)=1$.

Across all 37 exponents there were 82,990,853 root choices, 497,913,423 choices with $S>0$ and 62,689 exact matches. All 22,493 matches with $xy\ne0$ occurred at $(k,j)=(4,1)$, and each failed coprimality. Counts include all loop choices. See [the GCC log](cubes-gcc-112.log) and [the Clang log](cubes-clang-112.log) for each $(k,j)$.

### Arithmetic and cross-checks

The norm cutoff is found by binary search with a division guard before multiplication and excluded upper endpoint $2^{28}$. The integers $a,b$ are below $2^{15}$. Each coefficient of an Eisenstein integer $w$ has absolute value at most $2|w|/\sqrt3$, by completing the square in the norm. In computing consecutive powers through $\alpha^k$, each coefficient product has absolute value at most $(4/3)|\alpha|^k<(4/3)2^{56}$. Each output coefficient uses at most three products. Multiplication by $\rho$, rotations and extraction of $x,y$ also fit in signed 64 bits. In particular
\[
 0<3^j |S|\le 2\cdot3^{3j/2}|\alpha|^k<6\sqrt3\,2^{56}<2^{60}
\]
for each nonzero trace. The target list stops by base $2^{15}$, and every multiplication in that list fits in unsigned 128 bits. The C++ program only tests the trace and never cubes the large signed integers.

[The Python check](cubes_crosscheck.py) uses coordinates $(t+d\sqrt{-3})/2$, lists all six units explicitly and directly tests $x^3+y^3$ with unbounded integers. It verifies the full norm limits and all root counts, using $t\ge3d\ge0$, $t\equiv d\bmod2$ and $t^2+3d^2\le4m$. It reproduces all match counts at full size for $8\le k\le40$, and for every $4\le k\le40$ at five smaller limits up to $2^{56}$. See [cubes-crosscheck.log](cubes-crosscheck.log). The full-size $4\le k\le7$ match counts come from the two compiler runs of the same C++ search.
