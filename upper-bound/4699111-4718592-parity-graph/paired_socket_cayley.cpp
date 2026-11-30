// Exact finite search over loopless directed Cayley tests of the 15-bit simplex code.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int n = 15;
constexpr int full = (1 << n) - 1;
using Rows = std::array<int, n>;

int popcount(int mask) { return __builtin_popcount(unsigned(mask)); }
int low_index(int mask) { return __builtin_ctz(unsigned(mask)); }

bool augment(const Rows &rows, int left, int active, int &seen, Rows &mates) {
    int candidates = rows[left] & active & ~seen;
    while (candidates) {
        int target = low_index(candidates);
        int bit = 1 << target;
        seen |= bit;
        if (mates[target] < 0 || augment(rows, mates[target], active, seen, mates)) {
            mates[target] = left;
            return true;
        }
        candidates &= ~seen;
    }
    return false;
}

int deficiency(const Rows &rows, int active) {
    Rows mates;
    mates.fill(-1);
    int result = 0;
    for (int mask = active; mask; mask &= mask - 1) {
        int seen = 0;
        result += !augment(rows, low_index(mask), active, seen, mates);
    }
    return result;
}

int permute_shifts(int shifts, int unit) {
    int result = 0;
    for (int s = 1; s < n; ++s)
        if (shifts & (1 << s))
            result |= 1 << ((unit * s) % n);
    return result;
}

int main() {
    // alpha^4 = alpha + 1. Take the low binary coefficient as a nonzero functional.
    int representative = 0, elem = 1;
    for (int i = 0; i < n; ++i) {
        representative |= (elem & 1) << i;
        elem <<= 1;
        if (elem & 16) elem ^= 19;
    }
    if (elem != 1 || popcount(representative) != 8) return 1;
    for (int degree = 2; degree < n; ++degree) {
        int tested = 0, honest = 0, scored = 0;
        int best = -1, arg = 0;
        std::vector<int> best_hist;
        for (int shifts = 0; shifts <= full; shifts += 2) {
            if (popcount(shifts) != degree) continue;
            // Frobenius and reversal preserve all scores and the simplex source,
            // the latter by transposing the biadjacency matrix.
            bool canonical = true;
            for (int u : {1, 2, 4, 8, -1, -2, -4, -8})
                canonical &= shifts <= permute_shifts(shifts, u + n);
            if (!canonical) continue;
            ++tested;
            Rows rows;
            for (int i = 0; i < n; ++i)
                rows[i] = ((shifts << i) | (shifts >> (n - i))) & full;
            if (deficiency(rows, representative) != 0) continue;
            ++honest;
            // For larger degree, evaluate only inclusion-minimal honest sets.
            // Adding a shift can only decrease every word's envelope.
            if (degree > 5) {
                bool minimal = true;
                for (int s = 1; s < n; ++s) {
                    if (!(shifts & (1 << s))) continue;
                    Rows reduced = rows;
                    for (int i = 0; i < n; ++i) reduced[i] ^= 1 << ((s + i) % n);
                    if (!deficiency(reduced, representative)) {
                        minimal = false;
                        break;
                    }
                }
                if (!minimal) continue;
            }
            ++scored;
            std::vector<unsigned char> cost(full + 1);
            for (int active = 0; active <= full; ++active)
                cost[active] = 2 * deficiency(rows, active);
            for (int j = 0; j < n; ++j)
                for (int active = 0; active <= full; ++active)
                    if (!(active & (1 << j))) {
                        auto &a = cost[active], &b = cost[active ^ (1 << j)];
                        if (a + 1 < b) b = a + 1;
                        if (b + 1 < a) a = b + 1;
                    }
            int sum = std::accumulate(cost.begin(), cost.end(), 0);
            if (sum > best) {
                best = sum;
                arg = shifts;
                best_hist.assign(n + 1, 0);
                for (int d : cost) ++best_hist[d];
            }
        }
        std::cout << "degree " << degree << ": " << tested << " orbits, " << honest
                  << " honest, " << scored << " scored, max sum " << best << ", shifts";
        for (int s = 1; s < n; ++s) if (arg & (1 << s)) std::cout << ' ' << s;
        std::cout << ", histogram";
        for (int c : best_hist) if (c) std::cout << ' ' << c;
        std::cout << std::endl;
    }
}
