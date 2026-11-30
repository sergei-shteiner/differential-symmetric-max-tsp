// Check every gluing of two canonical weighted linear forests supplied by
// forest_profiles.py. Four port labels are fixed, and 4..11 are nonports.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

constexpr int limit = 16;
bool one_against_three = false;
using Labels = std::array<int, limit>;

struct Edge {
    int u, v, reward;
};

struct State {
    Labels degree{};
    Labels component{};

    State() { std::iota(component.begin(), component.end(), 0); }

    bool fits(int u, int v) const {
        return degree[u] < 2 && degree[v] < 2 && component[u] != component[v];
    }

    void add(int u, int v) {
        const int from = component[v], to = component[u];
        for (int& label : component) {
            if (label == from) label = to;
        }
        ++degree[u];
        ++degree[v];
    }

    int penalty() const {
        if (one_against_three) {
            const int large = int(degree[1] < 2) + int(degree[2] < 2) + int(degree[3] < 2);
            return std::min(large, 1 + int(degree[0] < 2));
        }
        const int top = int(degree[0] < 2) + int(degree[1] < 2);
        const int bottom = int(degree[2] < 2) + int(degree[3] < 2);
        return std::min(top, bottom);
    }
};

struct Template {
    int n;
    std::vector<Edge> edges;
    int price[limit][limit]{};
    State full;
};

bool read_template(Template& t, int budget, unsigned int active) {
    int edge_count;
    if (!(std::cin >> t.n >> edge_count) || t.n < 4 || t.n > limit) return false;
    int total = 0;
    for (int j = 0; j < edge_count; ++j) {
        Edge e{};
        if (!(std::cin >> e.u >> e.v >> e.reward)) return false;
        if (e.u < 0 || e.v < 0 || e.u >= t.n || e.v >= t.n ||
            e.reward < 1 || e.reward > 2 || !t.full.fits(e.u, e.v)) return false;
        t.full.add(e.u, e.v);
        t.price[e.u][e.v] = t.price[e.v][e.u] = e.reward;
        t.edges.push_back(e);
        total += e.reward;
    }
    for (int v = 0; v < 4; ++v) {
        if ((active >> v) & 1u) {
            if (t.full.degree[v] > 1) return false;
        } else if (t.full.degree[v] != 2) {
            return false;
        }
    }
    return total == budget;
}

bool violates(const std::vector<Edge>& edges, unsigned int i,
              const State& state, int weight, int budget) {
    if (weight + state.penalty() > budget) return true;
    if (i == edges.size()) return false;
    const auto e = edges[i];
    if (state.fits(e.u, e.v)) {
        State next = state;
        next.add(e.u, e.v);
        if (violates(edges, i + 1, next, weight + e.reward, budget)) return true;
    }
    return violates(edges, i + 1, state, weight, budget);
}

struct Counts {
    std::uint64_t gluings = 0, forest_searches = 0;
};

void check(const Template& a, const Template& b, const Labels& image,
           int budget, Counts& counts) {
    ++counts.gluings;
    // A reward conflict on an identified edge would raise one canonical
    // score above the allowed budget. A positive augmenting edge does too.
    for (const auto e : b.edges) {
        const int u = image[e.u], v = image[e.v];
        const int current = a.price[u][v];
        if (current && current != e.reward) return;
        if (!current && a.full.fits(u, v)) return;
    }
    Labels inverse;
    inverse.fill(-1);
    for (int j = 0; j < b.n; ++j) inverse[image[j]] = j;
    for (const auto e : a.edges) {
        const int u = inverse[e.u], v = inverse[e.v];
        if (u >= 0 && v >= 0 && b.price[u][v]) continue;
        // Nonports unmatched by this injection are isolated in B.
        if (u < 0 && v < 0) return;
        if (u < 0 && b.full.degree[v] < 2) return;
        if (v < 0 && b.full.degree[u] < 2) return;
        if (u >= 0 && v >= 0 && b.full.fits(u, v)) return;
    }

    std::vector<Edge> edges = a.edges;
    for (const auto e : b.edges) {
        const int u = image[e.u], v = image[e.v];
        if (!a.price[u][v]) edges.push_back({u, v, e.reward});
    }
    ++counts.forest_searches;
    if (!violates(edges, 0, State{}, 0, budget)) {
        std::cerr << "Feasible gadget at K=" << budget << '\n';
        for (const auto e : edges) {
            std::cerr << e.u << " " << e.v << " " << e.reward << '\n';
        }
        std::exit(2);
    }
}

void injections(const Template& a, const Template& b, Labels& image,
                int j, unsigned int used, int budget, Counts& counts) {
    if (j == b.n) {
        check(a, b, image, budget, counts);
        return;
    }
    for (int i = 4; i < a.n; ++i) {
        const unsigned int bit = 1u << i;
        if (used & bit) continue;
        image[j] = i;
        injections(a, b, image, j + 1, used | bit, budget, counts);
    }
}

int main(int argc, char** argv) {
    one_against_three = argc == 2 && std::string(argv[1]) == "--one-three";
    int budget, size;
    if (!(std::cin >> budget >> size)) return 1;
    int other_size = 0;
    if (one_against_three && !(std::cin >> other_size)) return 1;
    std::vector<Template> templates(size);
    for (auto& t : templates) {
        if (!read_template(t, budget, one_against_three ? 1u : 3u)) return 1;
    }
    Counts counts;
    if (one_against_three) {
        std::vector<Template> other(other_size);
        for (auto& t : other) {
            if (!read_template(t, budget - 1, 14u)) return 1;
        }
        for (const auto& a : templates) {
            for (const auto& b : other) {
                Labels image{0, 1, 2, 3};
                if (a.n >= b.n) injections(a, b, image, 4, 0, budget, counts);
                else injections(b, a, image, 4, 0, budget, counts);
            }
        }
        std::cout << "K=" << budget << ": " << size << " and " << other_size
                  << " templates, " << counts.gluings << " gluings, "
                  << counts.forest_searches << " full forest searches; no feasible gadget.\n";
        return 0;
    }
    for (const auto& a : templates) {
        for (const auto& b : templates) {
            // Swapping both port pairs and the witnesses makes A the larger.
            if (a.n < b.n) continue;
            Labels image{2, 3, 0, 1};
            injections(a, b, image, 4, 0, budget, counts);
        }
    }
    std::cout << "K=" << budget << ": " << size << " templates, "
              << counts.gluings << " gluings, " << counts.forest_searches
              << " full forest searches; no feasible gadget.\n";
}
