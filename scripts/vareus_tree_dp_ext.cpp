#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

struct Val {
    double p = -1e100;
    double s = -1e100;
    bool valid = false;
};

static inline bool is_better(const Val& a, const Val& b, double eps = 1e-10) {
    if (!a.valid) return false;
    if (!b.valid) return true;
    if (a.p > b.p + eps) return true;
    if (std::fabs(a.p - b.p) <= eps && a.s > b.s + 1e-12) return true;
    return false;
}

static inline int edge_type_idx(int a, int b) {
    if (a > b) std::swap(a, b);
    if (a == 1 && b == 1) return 0;
    if (a == 1 && b == 2) return 1;
    if (a == 1 && b == 3) return 2;
    if (a == 1 && b == 4) return 3;
    if (a == 2 && b == 2) return 4;
    if (a == 2 && b == 3) return 5;
    if (a == 2 && b == 4) return 6;
    if (a == 3 && b == 3) return 7;
    if (a == 3 && b == 4) return 8;
    return 9;
}

static const char* EDGE_TYPE_NAMES[10] = {
    "m11", "m12", "m13", "m14", "m22", "m23", "m24", "m33", "m34", "m44"
};

struct Choice {
    uint8_t valid = 0;
    uint8_t m1 = 0;
    uint8_t l1 = 0;
    uint8_t m2 = 0;
    uint8_t l2 = 0;
    uint8_t d_child = 0;
};

struct DPSolver {
    int N = 0;
    double w_p[5][5] = {};
    double w_s[5][5] = {};
    std::vector<Val> dp;
    std::vector<Val> comb;
    std::vector<Choice> comb_ch;

    inline int dp_idx(int m, int l, int d) const {
        return ((m * (N + 1) + l) * 5) + d;
    }
    inline int comb_idx(int d, int c, int m, int l) const {
        return ((((d - 2) * 5 + c) * (N + 1) + m) * (N + 1)) + l;
    }

    static double eus_weight(int a, int b, double lam) {
        double da = static_cast<double>(a);
        double db = static_cast<double>(b);
        return std::sqrt(da * da + db * db + lam * da * db);
    }

    void solve(int max_n, double lam_p, double lam_s) {
        N = max_n;
        for (int a = 1; a <= 4; ++a) {
            for (int b = 1; b <= 4; ++b) {
                w_p[a][b] = eus_weight(a, b, lam_p);
                w_s[a][b] = eus_weight(a, b, lam_s);
            }
        }
        dp.assign((N + 1) * (N + 1) * 5, Val{});
        comb.assign(3 * 5 * (N + 1) * (N + 1), Val{});
        comb_ch.assign(3 * 5 * (N + 1) * (N + 1), Choice{});

        dp[dp_idx(1, 1, 1)] = {0.0, 0.0, true};
        for (int d = 2; d <= 4; ++d) {
            comb[comb_idx(d, 0, 0, 0)] = {0.0, 0.0, true};
            comb_ch[comb_idx(d, 0, 0, 0)].valid = 1;
        }

        for (int m = 1; m <= N; ++m) {
            if (m >= 2) {
                for (int d = 2; d <= 4; ++d) {
                    int c = d - 1;
                    for (int l = 1; l <= m - 1; ++l) {
                        const Val& v = comb[comb_idx(d, c, m - 1, l)];
                        if (v.valid) dp[dp_idx(m, l, d)] = v;
                    }
                }
            }
            for (int d = 2; d <= 4; ++d) {
                for (int c = 1; c <= d; ++c) {
                    for (int m1 = 0; m1 <= N - 1 - m; ++m1) {
                        int tm = m1 + m;
                        for (int l1 = (m1 == 0 ? 0 : 1); l1 <= m1; ++l1) {
                            const Val& base = comb[comb_idx(d, c - 1, m1, l1)];
                            if (!base.valid) continue;
                            for (int l2 = 1; l2 <= m; ++l2) {
                                int tl = l1 + l2;
                                if (tl > N) continue;
                                for (int dc = 1; dc <= 4; ++dc) {
                                    const Val& sub = dp[dp_idx(m, l2, dc)];
                                    if (!sub.valid) continue;
                                    Val cand;
                                    cand.p = base.p + sub.p + w_p[d][dc];
                                    cand.s = base.s + sub.s + w_s[d][dc];
                                    cand.valid = true;
                                    Val& dst = comb[comb_idx(d, c, tm, tl)];
                                    if (is_better(cand, dst)) {
                                        dst = cand;
                                        Choice ch;
                                        ch.valid = 1;
                                        ch.m1 = static_cast<uint8_t>(m1);
                                        ch.l1 = static_cast<uint8_t>(l1);
                                        ch.m2 = static_cast<uint8_t>(m);
                                        ch.l2 = static_cast<uint8_t>(l2);
                                        ch.d_child = static_cast<uint8_t>(dc);
                                        comb_ch[comb_idx(d, c, tm, tl)] = ch;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    void reconstruct_comb(int d, int c, int m, int l, int parent_id,
                          int& next_id, std::vector<std::pair<int, int>>& edges) const {
        if (c == 0) return;
        const Choice& ch = comb_ch[comb_idx(d, c, m, l)];
        reconstruct_comb(d, c - 1, ch.m1, ch.l1, parent_id, next_id, edges);
        int cid = next_id++;
        edges.push_back({parent_id, cid});
        if (ch.d_child >= 2) {
            reconstruct_comb(ch.d_child, ch.d_child - 1, ch.m2 - 1, ch.l2, cid, next_id, edges);
        }
    }

    bool get_best(int n, int k, Val& out_val, std::vector<std::pair<int, int>>& out_edges,
                  std::array<int, 10>& out_ecounts, int& out_root_deg) const {
        Val best;
        int best_dr = -1;
        for (int dr = 2; dr <= 4; ++dr) {
            const Val& v = comb[comb_idx(dr, dr, n - 1, k)];
            if (is_better(v, best)) {
                best = v;
                best_dr = dr;
            }
        }
        if (!best.valid) return false;
        out_val = best;
        out_root_deg = best_dr;
        out_edges.clear();
        int next_id = 1;
        reconstruct_comb(best_dr, best_dr, n - 1, k, 0, next_id, out_edges);

        std::vector<int> deg(n, 0);
        for (const auto& e : out_edges) {
            deg[e.first]++;
            deg[e.second]++;
        }
        out_ecounts.fill(0);
        for (const auto& e : out_edges) {
            out_ecounts[edge_type_idx(deg[e.first], deg[e.second])]++;
        }
        return true;
    }
};

static std::string ecounts_json(const std::array<int, 10>& ec) {
    std::ostringstream os;
    os << "{";
    for (int i = 0; i < 10; ++i) {
        if (i) os << ", ";
        os << "\"" << EDGE_TYPE_NAMES[i] << "\": " << ec[i];
    }
    os << "}";
    return os.str();
}

static std::string edges_json(const std::vector<std::pair<int, int>>& edges) {
    std::ostringstream os;
    os << "[";
    for (size_t i = 0; i < edges.size(); ++i) {
        if (i) os << ", ";
        os << "[" << edges[i].first << ", " << edges[i].second << "]";
    }
    os << "]";
    return os.str();
}

struct FlipRecord {
    int n = 0;
    int k = 0;
    double lam = 0.0;
    double f_lam_opt_lam = 0.0;
    double f_1_opt_lam = 0.0;
    double f_1_opt_1 = 0.0;
    double f_lam_opt_1 = 0.0;
    double gap = 0.0;
    std::array<int, 10> ec_lam = {};
    std::array<int, 10> ec_1 = {};
    std::vector<std::pair<int, int>> edges_lam;
    std::vector<std::pair<int, int>> edges_1;
};

struct LamSummary {
    double lam = 0.0;
    int pairs_tested = 0;
    int flips_found = 0;
    int first_flip_n = -1;
    int first_flip_k = -1;
    double max_gap = 0.0;
};

int main(int argc, char** argv) {
    int nmin = 5, nmax = 35, threads = 24;
    std::string out_path = "release_vareus/receipts/vareus_dp_n35_results.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--nmin" && i + 1 < argc) nmin = std::stoi(argv[++i]);
        else if (a == "--nmax" && i + 1 < argc) nmax = std::stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else {
            std::cerr << "Unknown arg: " << a << "\n";
            return 2;
        }
    }

    // Build deduplicated lambda grid: fine [-1.995, -1.500] step 0.005 + coarse [-1.999, 1.99]
    std::vector<double> lams;
    auto add_lam = [&](double x) {
        for (double y : lams) {
            if (std::fabs(x - y) < 1e-9) return;
        }
        lams.push_back(x);
    };
    add_lam(-1.999);
    for (int i = 0; i <= 99; ++i) {
        add_lam(-1.995 + 0.005 * static_cast<double>(i));
    }
    for (double x : {-1.99, -1.98, -1.97, -1.965, -1.96, -1.95, -1.90, -1.75, -1.50,
                     -1.25, -1.0, -0.5, 0.0, 0.5, 1.5, 1.99}) {
        add_lam(x);
    }
    std::sort(lams.begin(), lams.end());

    // Precompute lambda = 1 reference once (shared read-only across all threads)
    DPSolver ref_1;
    ref_1.solve(nmax, 1.0, 1.0);
    struct RefEntry {
        bool valid = false;
        Val v1;
        std::array<int, 10> ec1 = {};
        std::vector<std::pair<int, int>> e1;
    };
    std::vector<std::vector<RefEntry>> refs(nmax + 1, std::vector<RefEntry>(nmax + 1));
    for (int n = nmin; n <= nmax; ++n) {
        int kmax = std::min(n - 1, (2 * n + 2) / 3);
        for (int k = 2; k <= kmax; ++k) {
            int dr = 0;
            if (ref_1.get_best(n, k, refs[n][k].v1, refs[n][k].e1, refs[n][k].ec1, dr)) {
                refs[n][k].valid = true;
            }
        }
    }

    auto eval_ec = [](const std::array<int, 10>& ec, double lam) {
        static const int DA[10] = {1, 1, 1, 1, 2, 2, 2, 3, 3, 4};
        static const int DB[10] = {1, 2, 3, 4, 2, 3, 4, 3, 4, 4};
        double s = 0.0;
        for (int i = 0; i < 10; ++i) {
            if (ec[i]) s += ec[i] * DPSolver::eus_weight(DA[i], DB[i], lam);
        }
        return s;
    };

    std::vector<LamSummary> summaries(lams.size());
    std::vector<std::vector<FlipRecord>> flips_per_lam(lams.size());
    std::atomic<size_t> next_idx{0};
    std::mutex log_mtx;

    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= lams.size()) break;
            double lam = lams[idx];
            LamSummary sum;
            sum.lam = lam;
            DPSolver s_lam;
            s_lam.solve(nmax, lam, 1.0);

            for (int n = nmin; n <= nmax; ++n) {
                int kmax = std::min(n - 1, (2 * n + 2) / 3);
                for (int k = 2; k <= kmax; ++k) {
                    if (!refs[n][k].valid) continue;
                    Val v_lam;
                    std::vector<std::pair<int, int>> e_lam;
                    std::array<int, 10> ec_lam;
                    int dr_lam = 0;
                    if (!s_lam.get_best(n, k, v_lam, e_lam, ec_lam, dr_lam)) continue;
                    sum.pairs_tested++;

                    double f_lam_T1 = eval_ec(refs[n][k].ec1, lam);
                    double gap = v_lam.p - f_lam_T1;
                    if (gap > sum.max_gap) sum.max_gap = gap;
                    if (gap > 1e-7) {
                        sum.flips_found++;
                        if (sum.first_flip_n < 0) {
                            sum.first_flip_n = n;
                            sum.first_flip_k = k;
                        }
                        // Save all flips at lam = -1.999 and lam = -1.99, plus first 3 for others
                        if (std::fabs(lam + 1.999) < 1e-9 || std::fabs(lam + 1.99) < 1e-9 ||
                            std::fabs(lam + 1.965) < 1e-9 || std::fabs(lam + 1.97) < 1e-9 ||
                            sum.flips_found <= 3) {
                            flips_per_lam[idx].push_back({
                                n, k, lam,
                                v_lam.p, eval_ec(ec_lam, 1.0),
                                refs[n][k].v1.p, f_lam_T1,
                                gap, ec_lam, refs[n][k].ec1, e_lam, refs[n][k].e1
                            });
                        }
                    }
                }
            }
            summaries[idx] = sum;
            if (sum.flips_found > 0 || std::fabs(lam + 1.96) < 1e-9 ||
                std::fabs(lam + 1.95) < 1e-9 || std::fabs(lam + 1.75) < 1e-9 ||
                std::fabs(lam) < 1e-9 || std::fabs(lam - 1.99) < 1e-9) {
                std::lock_guard<std::mutex> lk(log_mtx);
                std::cout << std::fixed << std::setprecision(3)
                          << "[lam=" << std::setw(6) << lam << "] pairs=" << sum.pairs_tested
                          << " flips=" << sum.flips_found
                          << " first=(" << sum.first_flip_n << "," << sum.first_flip_k << ")"
                          << " max_gap=" << std::setprecision(6) << sum.max_gap << "\n"
                          << std::flush;
            }
        }
    };

    int nt = std::min(threads, static_cast<int>(lams.size()));
    std::vector<std::thread> pool;
    for (int t = 0; t < nt; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    int total_pairs = 0;
    std::map<std::pair<int, int>, FlipRecord> unique_nk_best;
    for (size_t i = 0; i < lams.size(); ++i) {
        total_pairs += summaries[i].pairs_tested;
        for (const auto& f : flips_per_lam[i]) {
            auto key = std::make_pair(f.n, f.k);
            auto it = unique_nk_best.find(key);
            if (it == unique_nk_best.end() || f.gap > it->second.gap) {
                unique_nk_best[key] = f;
            }
        }
    }

    std::ofstream out(out_path);
    out << std::setprecision(15);
    out << "{\n";
    out << "  \"nmin\": " << nmin << ",\n";
    out << "  \"nmax\": " << nmax << ",\n";
    out << "  \"lambda_count\": " << lams.size() << ",\n";
    out << "  \"total_lambda_pairs_checked\": " << total_pairs << ",\n";
    out << "  \"unique_flip_nk_count\": " << unique_nk_best.size() << ",\n";
    out << "  \"summaries\": [\n";
    for (size_t i = 0; i < summaries.size(); ++i) {
        const auto& s = summaries[i];
        out << "    {\"lambda\": " << s.lam
            << ", \"pairs_tested\": " << s.pairs_tested
            << ", \"flips_found\": " << s.flips_found
            << ", \"first_flip_n\": " << s.first_flip_n
            << ", \"first_flip_k\": " << s.first_flip_k
            << ", \"max_gap\": " << s.max_gap << "}"
            << (i + 1 < summaries.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"unique_flip_pairs\": [\n";
    size_t cnt = 0;
    for (const auto& kv : unique_nk_best) {
        const auto& f = kv.second;
        out << "    {\n";
        out << "      \"n\": " << f.n << ", \"k\": " << f.k << ", \"lambda\": " << f.lam << ",\n";
        out << "      \"f_lam_Tlam\": " << f.f_lam_opt_lam << ",\n";
        out << "      \"f_1_Tlam\": " << f.f_1_opt_lam << ",\n";
        out << "      \"f_1_T1\": " << f.f_1_opt_1 << ",\n";
        out << "      \"f_lam_T1\": " << f.f_lam_opt_1 << ",\n";
        out << "      \"gap\": " << f.gap << ",\n";
        out << "      \"ec_Tlam\": " << ecounts_json(f.ec_lam) << ",\n";
        out << "      \"ec_T1\": " << ecounts_json(f.ec_1) << ",\n";
        out << "      \"edges_Tlam\": " << edges_json(f.edges_lam) << ",\n";
        out << "      \"edges_T1\": " << edges_json(f.edges_1) << "\n";
        out << "    }" << (++cnt < unique_nk_best.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";

    std::cout << "[DONE] n in [" << nmin << "," << nmax << "], lambdas=" << lams.size()
              << ", total_pairs=" << total_pairs
              << ", unique_flip_nk=" << unique_nk_best.size() << "\n";
    return 0;
}
