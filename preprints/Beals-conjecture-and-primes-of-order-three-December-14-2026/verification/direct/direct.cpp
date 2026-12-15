#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>

using U = unsigned long long;
constexpr U N = 1ULL << 57;

int main() {
    std::set<U> S{1};
    for (U b = 2; b*b*b*b < N; ++b) {
        U p = b*b*b*b;
        for (;;) {
            S.insert(p);
            if (p > (N-1)/b) break;
            p *= b;
        }
    }
    std::unordered_set<U> T(S.begin(), S.end(), 1UL << 21);
    for (U b = 1; b*b*b < N; ++b) T.insert(b*b*b);

    U pairs = 0, sums = 0, diffs = 0, coprime_sums = 0, coprime_diffs = 0;
    for (auto i = S.begin(); i != S.end(); ++i) {
        for (auto j = i; j != S.end(); ++j) {
            U x = *i, y = *j;
            ++pairs;
            if (T.count(x+y)) {
                ++sums;
                if (std::gcd(x,y) == 1) ++coprime_sums;
            }
            if (T.count(y-x)) {
                ++diffs;
                if (std::gcd(x,y) == 1) ++coprime_diffs;
            }
        }
    }
    std::cout << "N=" << N << " |S|=" << S.size() << " |T|=" << T.size()
              << " pairs=" << pairs << '\n'
              << "x+y hits=" << sums << " coprime=" << coprime_sums << '\n'
              << "y-x hits=" << diffs << " coprime=" << coprime_diffs << '\n';
    return (coprime_sums || coprime_diffs) ? 1 : 0;
}
