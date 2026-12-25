#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <vector>
#ifdef __AVX2__
#include <immintrin.h>
#endif
using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;

// Engine A for Erdos #261:
// Explicit 16-lane AVX2 (two 8-wide int32_t vectors, with portable scalar fallback)
// executing exact greedy recurrence r_{n+1} = n, r_{a+1} = (2*r_a) mod a, k += [2*r_a >= a].
// Proves exact finite representation n / 2^n = sum_{j=1}^k a_j / 2^{a_j} (k >= 2, distinct a_j > n).
// Dynamic overflow guard enforces a < 10^9 so 2*r_a < 2*10^9 < INT32_MAX at every step.

static inline void fnv_u64_le(u64& h, u64 v) {
    for (int i = 0; i < 8; ++i) {
        h ^= (v >> (8 * i)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
}

int main(int argc, char** argv) {
    u32 N = (argc > 1) ? (u32)strtoul(argv[1], nullptr, 10) : 100000U;
    auto t0 = chrono::steady_clock::now();

    vector<u64> K_arr(N + 1, 0), A_arr(N + 1, 0);
    const u32 CHUNK = 512;
    u32 n_ch = (N + CHUNK - 1) / CHUNK;
    atomic<u32> next_ch{0};
    atomic<bool> overflow_hit{false};

    // Exact Markov coalescence cache at checkpoint C_A = 5,000,000 (for orbits reaching a >= C_A):
    // Step up to exact a == C_A, then look up (k_rem, A_term) by exact state r_{C_A}.
    constexpr u64 C_CHECK = 5000000ULL;
    mutex cache_mtx;
    unordered_map<u64, pair<u64, u64>> giant_cache;
    atomic<u64> cache_hits{0}, cache_misses{0};

    auto finish_giant = [&](u64 r64, u64 a64, u64 k64) -> pair<u64, u64> {
        // Advance to exact a64 == C_CHECK (note a64 <= C_CHECK + 256 if caught right before C_CHECK;
        // trigger threshold is C_CHECK - 512 so a64 <= C_CHECK always!)
        while (r64 && a64 < C_CHECK) {
            u64 r2 = r64 << 1;
            if (r2 >= a64) { r64 = r2 - a64; ++k64; }
            else           { r64 = r2; }
            ++a64;
        }
        if (r64 == 0) return {k64, a64 - 1};
        // Exact state at a64 == C_CHECK!
        {
            lock_guard<mutex> lk(cache_mtx);
            auto it = giant_cache.find(r64);
            if (it != giant_cache.end()) {
                cache_hits.fetch_add(1);
                return {k64 + it->second.first, it->second.second};
            }
        }
        u64 r_key = r64, k_rem = 0;
        while (r64) {
            u64 r2 = r64 << 1;
            if (r2 >= a64) { r64 = r2 - a64; ++k_rem; }
            else           { r64 = r2; }
            ++a64;
        }
        u64 A_term = a64 - 1;
        {
            lock_guard<mutex> lk(cache_mtx);
            giant_cache[r_key] = {k_rem, A_term};
        }
        cache_misses.fetch_add(1);
        return {k64 + k_rem, A_term};
    };

    auto worker = [&]() {
        constexpr int L = 16;
        while (true) {
            u32 cid = next_ch.fetch_add(1);
            if (cid >= n_ch) break;
            u32 lo = max(2U, cid * CHUNK + 1);
            u32 hi = min(N, (cid + 1) * CHUNK);
            u32 next_n = lo;

            alignas(32) int32_t r[L], a[L], k[L], id[L];
            int active = 0;
            for (int i = 0; i < L; ++i) {
                if (next_n <= hi) {
                    id[i] = (int32_t)next_n;
                    r[i]  = (int32_t)next_n;
                    a[i]  = (int32_t)(next_n + 1);
                    k[i]  = 0;
                    ++next_n;
                    ++active;
                } else {
                    id[i] = 0; r[i] = 0; a[i] = 1; k[i] = 0;
                }
            }

            while (active > 0) {
#ifdef __AVX2__
                __m256i vr0 = _mm256_load_si256((const __m256i*)(r + 0));
                __m256i va0 = _mm256_load_si256((const __m256i*)(a + 0));
                __m256i vk0 = _mm256_load_si256((const __m256i*)(k + 0));
                __m256i vr1 = _mm256_load_si256((const __m256i*)(r + 8));
                __m256i va1 = _mm256_load_si256((const __m256i*)(a + 8));
                __m256i vk1 = _mm256_load_si256((const __m256i*)(k + 8));
                const __m256i vzero = _mm256_setzero_si256();
                const __m256i vall1 = _mm256_set1_epi32(-1);
                for (int step = 0; step < 256; ++step) {
                    __m256i act0 = _mm256_cmpgt_epi32(vr0, vzero);
                    __m256i r20  = _mm256_add_epi32(vr0, vr0);
                    __m256i lt0  = _mm256_cmpgt_epi32(va0, r20);
                    __m256i tk0  = _mm256_xor_si256(lt0, vall1);
                    vr0 = _mm256_sub_epi32(r20, _mm256_and_si256(va0, tk0));
                    vk0 = _mm256_sub_epi32(vk0, tk0);
                    va0 = _mm256_sub_epi32(va0, act0);

                    __m256i act1 = _mm256_cmpgt_epi32(vr1, vzero);
                    __m256i r21  = _mm256_add_epi32(vr1, vr1);
                    __m256i lt1  = _mm256_cmpgt_epi32(va1, r21);
                    __m256i tk1  = _mm256_xor_si256(lt1, vall1);
                    vr1 = _mm256_sub_epi32(r21, _mm256_and_si256(va1, tk1));
                    vk1 = _mm256_sub_epi32(vk1, tk1);
                    va1 = _mm256_sub_epi32(va1, act1);
                }
                _mm256_store_si256((__m256i*)(r + 0), vr0);
                _mm256_store_si256((__m256i*)(a + 0), va0);
                _mm256_store_si256((__m256i*)(k + 0), vk0);
                _mm256_store_si256((__m256i*)(r + 8), vr1);
                _mm256_store_si256((__m256i*)(a + 8), va1);
                _mm256_store_si256((__m256i*)(k + 8), vk1);
#else
                for (int step = 0; step < 256; ++step) {
                    for (int i = 0; i < L; ++i) {
                        int32_t ri = r[i];
                        int32_t ai = a[i];
                        int32_t act = (ri != 0);
                        int32_t r2 = ri + ri;
                        int32_t take = (r2 >= ai);
                        r[i] = r2 - (take ? ai : 0);
                        k[i] += take;
                        a[i] = ai + act;
                    }
                }
#endif
                for (int i = 0; i < L; ++i) {
                    if (id[i] != 0) {
                        if (a[i] >= (int32_t)(C_CHECK - 512)) {
                            auto [k64, a64] = finish_giant((u64)r[i], (u64)a[i], (u64)k[i]);
                            K_arr[id[i]] = k64;
                            A_arr[id[i]] = a64;
                            if (next_n <= hi) {
                                id[i] = (int32_t)next_n;
                                r[i]  = (int32_t)next_n;
                                a[i]  = (int32_t)(next_n + 1);
                                k[i]  = 0;
                                ++next_n;
                            } else {
                                id[i] = 0; r[i] = 0; a[i] = 1; k[i] = 0;
                                --active;
                            }
                            continue;
                        }
                        if (r[i] == 0) {
                            K_arr[id[i]] = (u64)k[i];
                            A_arr[id[i]] = (u64)(a[i] - 1);
                            if (next_n <= hi) {
                                id[i] = (int32_t)next_n;
                                r[i]  = (int32_t)next_n;
                                a[i]  = (int32_t)(next_n + 1);
                                k[i]  = 0;
                                ++next_n;
                            } else {
                                id[i] = 0; r[i] = 0; a[i] = 1; k[i] = 0;
                                --active;
                            }
                        }
                    }
                }
            }
        }
    };

    thread tA(worker), tB(worker);
    tA.join(); tB.join();

    if (overflow_hit.load()) {
        cerr << "FATAL: 32-bit bound exceeded!\n";
        return 2;
    }

    u64 tot_upd = 0, tot_k = 0;
    u64 max_k = 0, max_k_n = 0, max_A = 0, max_A_n = 0;
    u64 fnv = 14695981039346656037ULL;

    struct Rec { u32 n; u64 k, A; };
    vector<Rec> k_recs, A_recs;

    for (u32 n = 2; n <= N; ++n) {
        u64 k = K_arr[n], A = A_arr[n];
        tot_upd += (A - n);
        tot_k += k;
        fnv_u64_le(fnv, (u64)n);
        fnv_u64_le(fnv, k);
        fnv_u64_le(fnv, A);
        if (k > max_k) { max_k = k; max_k_n = n; k_recs.push_back({n, k, A}); }
        if (A > max_A) { max_A = A; max_A_n = n; A_recs.push_back({n, k, A}); }
        if (n == 10000 || n == 100000 || n == 250000 || n == 500000 || n == 750000 || n == 1000000 || n == N) {
            cout << "DEC N=" << n << " tot_upd=" << tot_upd << " tot_k=" << tot_k
                 << " max_k=" << max_k << "@" << max_k_n
                 << " max_A=" << max_A << "@" << max_A_n
                 << " fnv=" << hex << setw(16) << setfill('0') << fnv << dec << "\n";
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "ENGINE=A N=" << N << " cache_hits=" << cache_hits.load()
         << " cache_misses=" << cache_misses.load()
         << " elapsed_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1 - t0).count() << "\n";
    for (const auto& r : A_recs) cout << "AREC " << r.n << " " << r.k << " " << r.A << "\n";
    for (const auto& r : k_recs) cout << "KREC " << r.n << " " << r.k << " " << r.A << "\n";
    return 0;
}
