// Two cubes after the Eisenstein height bound. See README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using U = unsigned __int128;

// Largest integer n with n^k < 2^bits. Avoid overflowing multiplication.
static I max_norm(int k, int bits) {
    U limit = (U(1) << bits) - 1;
    I lo = 1, hi = I(1) << 28;
    while (hi - lo > 1) {
        I n = (lo + hi) / 2;
        U value = 1;
        int i = 0;
        while (i < k && value <= limit/n) {
            value *= n;
            ++i;
        }
        if (i == k) lo = n;
        else hi = n;
    }
    return lo;
}

// 3^j |Tr(beta)| < 2^60. Mark residues of all eligible k-th powers,
// then test exact membership in the sorted list.
struct Targets {
    static constexpr I mod = 16*5*13*17;
    std::array<bool, mod> possible{};
    std::vector<I> powers;

    explicit Targets(int k) {
        const U limit = U(1) << 60;
        for (U a = 1; ; ++a) {
            U t = 1;
            for (int i = 0; i < k && t < limit; ++i) t *= a;
            if (t >= limit) break;
            powers.push_back(I(t));
            possible[t % mod] = true;
        }
    }

    bool contains(I w) const {
        return possible[w % mod] &&
               std::binary_search(powers.begin(), powers.end(), w);
    }
};

// c+d*zeta, with zeta^2 = -1-zeta and rho = 1+2*zeta.
struct Eisenstein {
    I c, d;
    Eisenstein times(Eisenstein y) const {
        return {c*y.c - d*y.d, c*y.d + d*y.c - d*y.d};
    }
    Eisenstein rotate() const { return {-d, c-d}; }
    Eisenstein times_rho() const { return {c-2*d, 2*c-d}; }
};

struct Counts {
    I positive = 0, exact = 0, nonzero = 0, primitive = 0;
};

// Among each pair of opposite units exactly one gives S>0 unless S=0.
static void inspect(Eisenstein beta, int j, int k, const Targets& t, Counts& count) {
    for (int i = 0; i < 3; ++i, beta = beta.rotate()) {
        I x = beta.d-beta.c, y = -beta.c;
        if (x+y == 0) continue;
        if (x+y < 0) { x = -x; y = -y; }
        ++count.positive;
        if (!t.contains((j == 0 ? 1 : 3)*(x+y))) continue;
        ++count.exact;
        if (x == 0 || y == 0) continue;
        ++count.nonzero;
        if (std::gcd(x,y) != 1) continue;
        ++count.primitive;
        std::cout << "PRIMITIVE k=" << k << " j=" << j << " x=" << x
                  << " y=" << y << '\n';
    }
}

static I search(int k, int bits) {
    I bound = max_norm(k,bits), roots = 0;
    Targets t(k);
    Counts hits[2];
    // Every nonzero root is associated to a point here or its conjugate.
    for (I b = 0; 3*b*b <= bound; ++b) {
        for (I a = std::max<I>(1,2*b); a*a-a*b+b*b <= bound; ++a) {
            ++roots;
            Eisenstein alpha{a,b}, power = alpha;
            for (int i = 1; i < k; ++i) power = power.times(alpha);
            inspect(power,0,k,t,hits[0]);
            inspect(power.times_rho(),1,k,t,hits[1]);
        }
    }
    for (int j = 0; j <= 1; ++j) {
        const auto& h = hits[j];
        std::cout << "k=" << k << " j=" << j << " max_norm=" << bound
                  << " roots=" << roots << " positive=" << h.positive
                  << " exact=" << h.exact << " nonzero=" << h.nonzero
                  << " primitive=" << h.primitive << '\n';
    }
    return hits[0].primitive + hits[1].primitive;
}

int main(int argc, char** argv) {
    int bits = argc == 2 ? std::stoi(argv[1]) : 112;
    if (argc > 2 || bits < 1 || bits > 112) throw std::invalid_argument("bits in 1..112");
    std::cout << "norm_power_exclusive=2^" << bits << '\n';
    I bad = 0;
    for (int k = 4; k <= 40; ++k) bad += search(k,bits);
    std::cout << (bad ? "FAIL" : "PASS") << std::endl;
    return bad ? 1 : 0;
}
