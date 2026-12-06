#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

struct Pt { int x, y; };

static inline int area2(Pt a, Pt b, Pt c) {
    int v = (b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y);
    return v < 0 ? -v : v;
}

int full_min_area2(const std::vector<Pt>& pts) {
    int n = (int)pts.size(), ma = INT_MAX;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k)
                ma = std::min(ma, area2(pts[i], pts[j], pts[k]));
    return ma;
}

void save_witness(const std::string& path, int n, int ma, const std::vector<Pt>& pts, const std::string& tag) {
    std::ofstream out(path);
    out << "# OEIS A248866 " << tag << " witness n=" << n << " min_2area=" << ma << "\n";
    out << "n=" << n << "\n";
    for (auto p : pts) out << p.x << " " << p.y << "\n";
}

// Exact central involution symmetry DFS (STRICTLY even n = 2*k)
struct ExactC2 {
    int n, k, T, M;
    std::vector<Pt> P, Q;
    std::vector<std::vector<uint8_t>> pair_ok;
    std::vector<int> cur;
    std::vector<Pt> sol;
    long long nodes = 0, limit = 0;
    bool found = false;

    ExactC2(int n_, int T_, long long lim) : n(n_), k(n_/2), T(T_), limit(lim) {
        for (int x = 0; x < n; ++x)
            for (int y = 0; y < n; ++y) {
                int ix = n - 1 - x, iy = n - 1 - y;
                if (x < ix || (x == ix && y < iy)) { P.push_back({x, y}); Q.push_back({ix, iy}); }
            }
        M = (int)P.size();
        pair_ok.assign(M, std::vector<uint8_t>(M, 0));
        for (int i = 0; i < M; ++i)
            for (int j = i + 1; j < M; ++j)
                pair_ok[i][j] = pair_ok[j][i] = (area2(P[i], Q[i], P[j]) >= T ? 1 : 0);
    }

    inline bool triple_ok(int i, int j, int c) const {
        return area2(P[i], P[j], P[c]) >= T &&
               area2(P[i], P[j], Q[c]) >= T &&
               area2(P[i], Q[j], P[c]) >= T &&
               area2(Q[i], P[j], P[c]) >= T;
    }

    void dfs(const std::vector<int>& cand) {
        if (found || nodes >= limit) return;
        int d = (int)cur.size();
        if (d == k) {
            sol.clear();
            for (int i : cur) { sol.push_back(P[i]); sol.push_back(Q[i]); }
            if (full_min_area2(sol) >= T) found = true;
            return;
        }
        int need = k - d, sz = (int)cand.size();
        if (sz < need) return;
        for (int a = 0; a <= sz - need; ++a) {
            if (found || nodes >= limit) return;
            int u = cand[a];
            if (d == 0 && !(P[u].x <= P[u].y && P[u].y <= (n - 1) / 2)) continue;
            ++nodes;
            std::vector<int> nc;
            nc.reserve(sz - a - 1);
            for (int b = a + 1; b < sz; ++b) {
                int v = cand[b];
                if (!pair_ok[u][v]) continue;
                bool ok = true;
                for (int prev : cur) if (!triple_ok(prev, u, v)) { ok = false; break; }
                if (ok) nc.push_back(v);
            }
            if ((int)nc.size() >= need - 1) {
                cur.push_back(u);
                dfs(nc);
                cur.pop_back();
            }
        }
    }
};

// Exact 90-degree rotational symmetry (C_4) DFS for n = 4*k
struct ExactC4 {
    int n, k, T, M;
    std::vector<std::array<Pt, 4>> orb;
    std::vector<std::vector<uint8_t>> pair_ok;
    std::vector<int> cur;
    std::vector<Pt> sol;
    long long nodes = 0, limit = 0;
    bool found = false;

    static Pt rot(Pt p, int n) { return {n - 1 - p.y, p.x}; }

    ExactC4(int n_, int T_, long long lim) : n(n_), k(n_/4), T(T_), limit(lim) {
        int h = n / 2;
        for (int x = 0; x < h; ++x) {
            for (int y = 0; y < h; ++y) {
                Pt p0{x, y};
                Pt p1 = rot(p0, n);
                Pt p2 = rot(p1, n);
                Pt p3 = rot(p2, n);
                // Check self-triangles of the 4-orbit (a square: all 4 triangles equal area2 = 2*r^2)
                if (area2(p0, p1, p2) >= T) {
                    orb.push_back({p0, p1, p2, p3});
                }
            }
        }
        M = (int)orb.size();
        pair_ok.assign(M, std::vector<uint8_t>(M, 0));
        for (int i = 0; i < M; ++i) {
            for (int j = i + 1; j < M; ++j) {
                bool ok = true;
                // 2 from i, 1 from j (fix first from i = 0 by C4)
                for (int a = 1; a < 4 && ok; ++a)
                    for (int b = 0; b < 4 && ok; ++b)
                        if (area2(orb[i][0], orb[i][a], orb[j][b]) < T) ok = false;
                // 1 from i, 2 from j
                for (int a = 1; a < 4 && ok; ++a)
                    for (int b = 0; b < 4 && ok; ++b)
                        if (area2(orb[j][0], orb[j][a], orb[i][b]) < T) ok = false;
                pair_ok[i][j] = pair_ok[j][i] = ok ? 1 : 0;
            }
        }
    }

    inline bool triple_ok(int i, int j, int c) const {
        for (int b = 0; b < 4; ++b)
            for (int d = 0; d < 4; ++d)
                if (area2(orb[i][0], orb[j][b], orb[c][d]) < T) return false;
        return true;
    }

    void dfs(const std::vector<int>& cand) {
        if (found || nodes >= limit) return;
        int d = (int)cur.size();
        if (d == k) {
            sol.clear();
            for (int i : cur) for (int r = 0; r < 4; ++r) sol.push_back(orb[i][r]);
            if (full_min_area2(sol) >= T) found = true;
            return;
        }
        int need = k - d, sz = (int)cand.size();
        if (sz < need) return;
        for (int a = 0; a <= sz - need; ++a) {
            if (found || nodes >= limit) return;
            int u = cand[a];
            if (d == 0 && orb[u][0].x > orb[u][0].y) continue; // reflection break
            ++nodes;
            std::vector<int> nc;
            nc.reserve(sz - a - 1);
            for (int b = a + 1; b < sz; ++b) {
                int v = cand[b];
                if (!pair_ok[u][v]) continue;
                bool ok = true;
                for (int prev : cur) if (!triple_ok(prev, u, v)) { ok = false; break; }
                if (ok) nc.push_back(v);
            }
            if ((int)nc.size() >= need - 1) {
                cur.push_back(u);
                dfs(nc);
                cur.pop_back();
            }
        }
    }
};

int main() {
    std::cout << "=== Calibration ExactC2 on known even n=4,6,8,10,12 ===\n";
    for (int n : {4, 6, 8, 10, 12}) {
        int best = 0;
        for (int T = 1; T <= 12; ++T) {
            ExactC2 ex(n, T, 5000000LL);
            std::vector<int> all(ex.M);
            for (int i = 0; i < ex.M; ++i) all[i] = i;
            ex.dfs(all);
            if (ex.found) best = T;
            else {
                std::cout << "n=" << n << " max_C2=" << best << " (T=" << T << " "
                          << (ex.nodes >= ex.limit ? "LIMIT" : "EXHAUSTED") << " nodes=" << ex.nodes << ")\n";
                break;
            }
        }
    }

    std::cout << "\n=== ExactC2 on n=14,16,18 ===\n";
    for (auto [n, T] : std::vector<std::pair<int,int>>{{14, 6}, {14, 7}, {16, 8}, {16, 9}, {16, 10}, {18, 7}, {18, 8}, {18, 9}}) {
        auto t0 = std::chrono::steady_clock::now();
        ExactC2 ex(n, T, 4000000LL);
        std::vector<int> all(ex.M);
        for (int i = 0; i < ex.M; ++i) all[i] = i;
        ex.dfs(all);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[C2] n=" << n << " T=" << T << " -> "
                  << (ex.found ? "FOUND" : (ex.nodes >= ex.limit ? "LIMIT" : "EXHAUSTED"))
                  << " nodes=" << ex.nodes << " (" << dt << "s)\n" << std::flush;
        if (ex.found) {
            int ma = full_min_area2(ex.sol);
            save_witness("C2_n" + std::to_string(n) + "_T" + std::to_string(ma) + ".txt", n, ma, ex.sol, "C2");
        }
    }

    std::cout << "\n=== ExactC4 on n=4,8,12,16,20,24,28,32 ===\n";
    for (int n : {4, 8, 12, 16, 20, 24, 28, 32}) {
        int best = 0;
        int startT = (n >= 16) ? 7 : 1;
        for (int T = startT; T <= 15; ++T) {
            auto t0 = std::chrono::steady_clock::now();
            ExactC4 ex(n, T, 5000000LL);
            std::vector<int> all(ex.M);
            for (int i = 0; i < ex.M; ++i) all[i] = i;
            ex.dfs(all);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (ex.found) {
                int ma = full_min_area2(ex.sol);
                best = ma;
                std::cout << "[C4] n=" << n << " T=" << T << " -> FOUND ma=" << ma << " nodes=" << ex.nodes << " (" << dt << "s)\n" << std::flush;
                if (n >= 16 && ma >= 7) {
                    save_witness("C4_n" + std::to_string(n) + "_T" + std::to_string(ma) + ".txt", n, ma, ex.sol, "C4");
                }
                T = ma;
            } else {
                std::cout << "[C4] n=" << n << " T=" << T << " -> "
                          << (ex.nodes >= ex.limit ? "LIMIT" : "EXHAUSTED")
                          << " nodes=" << ex.nodes << " (" << dt << "s)  ";
                if (best == 0 && startT > 1) {
                    std::cout << "[best_C4>=" << startT << ": none]\n" << std::flush;
                } else {
                    std::cout << "[best_C4=" << best << "]\n" << std::flush;
                }
                break;
            }
        }
    }
    return 0;
}
