// Independent finite check for Beal's conjecture. See README.md for coverage and replay.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = unsigned __int128;
using Count = std::uint64_t;
using Set = std::vector<U>;

static std::string decimal(U x) {
    if (x < 10) return std::to_string(static_cast<unsigned>(x));
    return decimal(x / 10) + char('0' + x % 10);
}

static U gcd(U a, U b) {
    while (b) {
        U t = a % b;
        a = b;
        b = t;
    }
    return a;
}

// All positive values representable with exponent >= 4.
static Set powers(int bits) {
    U limit = U(1) << bits;
    Set v{1};
    for (int k = 4; k < bits; ++k) {
        for (U base = 2; ; ++base) {
            U x = 1;
            for (int j = 0; j < k && x < limit; ++j) x *= base;
            if (x >= limit) break;
            v.push_back(x);
        }
    }
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
    return v;
}

template<int K> static U power(U x) {
    static_assert(K == 3 || K == 4);
    if constexpr (K == 3) return x * x * x;
    else return x * x * x * x;
}

// Find the least positive base with K-th power >= x. The upper
// endpoint 2^25 suffices for both K=3 and K=4 at x < 2^74.
template<int K> static bool is_power(U x) {
    U lo = 1, hi = U(1) << 25;
    while (lo < hi) {
        U mid = (lo + hi) / 2;
        if (power<K>(mid) < x) lo = mid + 1;
        else hi = mid;
    }
    return power<K>(lo) == x;
}

// K=0 denotes membership in the supplied residual set. For differences
// admit both possible signs, even before comparing the full integers.
struct Sieve {
    std::vector<unsigned char> sum, diff;
    explicit Sieve(int m) : sum(2*m), diff(2*m) {}
};

template<int K> static Sieve sieve(int m, const Set& values) {
    Sieve s(m);
    if constexpr (K == 0) {
        for (U x : values) s.sum[x % m] = 1;
    } else {
        for (int a = 0; a < m; ++a) s.sum[power<K>(a) % m] = 1;
    }
    for (int a = 0; a < m; ++a) s.sum[m+a] = s.sum[a];
    for (int a = 0; a < m; ++a)
        s.diff[m+a] = s.diff[a] = s.sum[a] | s.sum[m-a];
    return s;
}

struct Entry {
    U value;
    int r, s;
};

template<int K> static bool match(U z, const Set& values) {
    if constexpr (K == 0) return std::binary_search(values.begin(), values.end(), z);
    else return is_power<K>(z);
}

static bool primitive(U x, U y, U z, bool sum) {
    if (gcd(x,y) != 1) return false;
    if (!sum) {
        if (x < y) std::swap(x,y);
        std::swap(x,z);  // x + y = z
    }
    #pragma omp critical
    std::cout << "PRIMITIVE " << decimal(x) << " + " << decimal(y)
              << " = " << decimal(z) << '\n';
    return true;
}

template<int K, int Q, int R, int S>
static Count search(U limit, const Set& values) {
    Sieve q = sieve<K>(Q,values), r = sieve<K>(R,values), s = sieve<K>(S,values);
    std::vector<std::vector<Entry>> buckets(Q);
    for (U x : values)
        buckets[x % Q].push_back({x, int(x % R), int(x % S)});

    Count pairs = 0, plus = 0, minus = 0, tested = 0, sums = 0, diffs = 0, bad = 0;
    #pragma omp parallel for schedule(dynamic,1) num_threads(4) \
            reduction(+:pairs,plus,minus,tested,sums,diffs,bad)
    for (int a = 0; a < Q; ++a) {
        const auto& A = buckets[a];
        if (A.empty()) continue;
        for (int b = a; b < Q; ++b) {
            const auto& B = buckets[b];
            if (B.empty()) continue;
            Count n = A.size();
            Count count = a == b ? n*(n+1)/2 : n*B.size();
            pairs += count;
            bool add = q.sum[a+b];
            bool sub = K != 0 && q.diff[Q+a-b];
            if (add) plus += count;
            if (sub) minus += count;
            if (!add && !sub) continue;

            for (std::size_t i = 0; i < A.size(); ++i) {
                const Entry& x = A[i];
                for (std::size_t j = a == b ? i : 0; j < B.size(); ++j) {
                    const Entry& y = B[j];
                    if (add && r.sum[x.r+y.r] && s.sum[x.s+y.s]) {
                        U z = x.value + y.value;
                        if (z < limit) {
                            ++tested;
                            if (match<K>(z,values)) {
                                ++sums;
                                bad += primitive(x.value,y.value,z,true);
                            }
                        }
                    }
                    if (sub && r.diff[R+x.r-y.r] && s.diff[S+x.s-y.s]) {
                        U z = x.value < y.value ? y.value-x.value : x.value-y.value;
                        if (z != 0) {
                            ++tested;
                            if (match<K>(z,values)) {
                                ++diffs;
                                bad += primitive(x.value,y.value,z,false);
                            }
                        }
                    }
                }
            }
        }
    }
    Count n = values.size();
    if (pairs != n*(n+1)/2) throw std::logic_error("incomplete pair count");
    std::cout << "target=" << (K ? std::to_string(K) : "residual")
              << " Q=" << Q << " R=" << R << " S=" << S
              << " pairs=" << pairs << " first_sum=" << plus << " first_diff=" << minus
              << " tested=" << tested << " equal_sum=" << sums << " equal_diff=" << diffs
              << " primitive=" << bad << std::endl;
    return bad;
}

int main(int argc, char** argv) {
    int bits = argc == 2 ? std::stoi(argv[1]) : 74;
    if (argc > 2 || bits < 1 || bits > 74) throw std::invalid_argument("bits in 1..74");
    U limit = U(1) << bits;
    Set all = powers(bits), residual;
    for (U x : all) if (!is_power<4>(x)) residual.push_back(x);
    std::cout << "limit_exclusive=" << decimal(limit) << " values=" << all.size()
              << " residual=" << residual.size() << std::endl;
    Count bad = search<3,9*7*13*19,31*37*43,61*67*73>(limit,all);
    bad += search<4,16*5*13*17,29*37*41,53*61*73>(limit,all);
    bad += search<0,257,499979,499973>(limit,residual);
    std::cout << (bad ? "FAIL" : "PASS") << std::endl;
    return bad ? 1 : 0;
}
