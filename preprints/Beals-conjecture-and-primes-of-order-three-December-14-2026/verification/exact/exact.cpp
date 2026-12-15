// g++ -std=c++17 -O3 -Wall -Wextra -fopenmp exact.cpp -o exact
// OMP_NUM_THREADS=22 ./exact
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = unsigned __int128;
using W = std::uint64_t;
using List = std::vector<U>;

// Append scale * a[k]^k * ... * a[e]^e < N for positive bases,
// restricting to odd bases when step = 2.
void append(List& out, unsigned k, unsigned e, U scale, U N, unsigned step) {
    if (e < k) {
        out.push_back(scale);
        return;
    }
    for (U a = 1; ; a += step) {
        U z = scale;
        for (unsigned j = 0; j < e; ++j) z *= a;
        // At a = 1, z < N. At the first failure, a/(a-step) <= 3
        // so z < 3^7 * 2^65. Even this last product fits.
        if (z >= N) return;
        append(out, k, e-1, z, N, step);
    }
}

List make_set(unsigned k, U N, bool odd, U scale = 1) {
    List out;
    const unsigned step = odd ? 2 : 1;
    append(out, k, 2*k-1, scale, N, step);
    if (k == 4) append(out, k, 2*k-1, 27*scale, N, step);
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Hashes use unsigned wraparound, dropping the high 64 bits only
// for indexing. Collisions are resolved by comparing full U keys.
struct Targets {
    static constexpr W a = 0x9e3779b97f4a7c15ULL;
    static constexpr W b = 0xd6e8feb86659fd93ULL;
    static W hash(U x, W m) { return (W(x)*m) >> 36; }
    std::vector<bool> first, second;
    List table;
    W mask;

    explicit Targets(const List& t) : first(1u<<28), second(1u<<28) {
        W n = 1;
        while (n < 2*t.size()) n *= 2;
        table.resize(n); // zero is never in t
        mask = n-1;
        for (U z : t) {
            first[hash(z,a)] = second[hash(z,b)] = true;
            W i = hash(z,a) & mask;
            while (table[i]) i = (i+1) & mask;
            table[i] = z;
        }
        for (U z : t) assert(contains(z));
    }

    bool contains(U z) const {
        W h = hash(z,a);
        if (!first[h] || !second[hash(z,b)]) return false;
        for (W i = h & mask; table[i]; i = (i+1) & mask)
            if (table[i] == z) return true;
        return false;
    }
};

bool coprime(U x, U y) {
    while (y) {
        U r = x % y;
        x = y;
        y = r;
    }
    return x == 1;
}

bool check(bool odd) {
    const unsigned bits = odd ? 65 : 57;
    const U N = U(1) << bits;
    const List X = make_set(4, N, odd, odd ? 8 : 1);
    const List Y = odd ? make_set(4, N, odd) : X;
    const List T = make_set(3, N, odd);
    std::cout << "N=2^" << bits << " |X|=" << X.size()
              << " |Y|=" << Y.size() << " |T|=" << T.size() << std::endl;
    const Targets target(T);
    W pairs=0, sums=0, diffs=0, cs=0, cd=0, sx=0, sy=0, dx=0, dy=0;
    #pragma omp parallel for schedule(static,1) reduction(+:pairs,sums,diffs,cs,cd,sx,sy,dx,dy)
    for (W i=0; i<X.size(); ++i) {
        const U x = X[i];
        for (W j=odd ? 0 : i; j<Y.size(); ++j) {
            const U y = Y[j];
            ++pairs;
            if (target.contains(x+y)) {
                ++sums;
                cs += coprime(x,y);
                sx += W(x);
                sy += W(y);
            }
            if (target.contains(y<x ? x-y : y-x)) {
                ++diffs;
                cd += coprime(x,y);
                dx += W(x);
                dy += W(y);
            }
        }
    }
    assert(pairs == (odd ? X.size()*Y.size() : X.size()*(X.size()+1)/2));
    std::cout << "pairs=" << pairs << '\n'
              << "x+y hits=" << sums << " coprime=" << cs << '\n'
              << "|y-x| hits=" << diffs << " coprime=" << cd << '\n'
              << "mod 2^64: sx=" << sx << " sy=" << sy << " dx=" << dx
              << " dy=" << dy << std::endl;
    return cs == 0 && cd == 0;
}

int main() {
    bool first = check(false);
    bool second = check(true);
    return first && second ? 0 : 1;
}
