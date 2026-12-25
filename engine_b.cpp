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
using i64 = int64_t;

// Engine B for Erdos #261 (completely independent implementation):
// - 8-lane 64-bit signed (two 4-wide int64_t AVX2 vectors, with portable scalar fallback)
//   so ZERO 32-bit overflow assumptions!
// - Complementary deficit formulation d = a - r (d == a represents r == 0):
//   In deficit space: take iff 2*d <= a (i.e. !(2*d > a)):
//     if act && take: d' = 2*d + 1,       k' = k + 1, a' = a + 1
//     if act && skip: d' = 2*d - a + 1,   k' = k,     a' = a + 1
//     if !act:        d' = d,             k' = k,     a' = a
// - Reverse chunk scheduling (from N down to 2) in batch size 192!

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
    const u32 CHUNK = 384;
    u32 n_ch = (N + CHUNK - 1) / CHUNK;
    atomic<u32> next_ch{0};

    // Independent Markov coalescence cache in deficit space at distinct checkpoint C_B = 8,000,000!
    constexpr i64 C_CHECK_B = 8000000LL;
    mutex cache_mtx;
    unordered_map<i64, pair<u64, u64>> giant_cache;
    atomic<u64> cache_hits{0}, cache_misses{0};

    auto finish_giant_b = [&](i64 d64, i64 a64, i64 k64) -> pair<u64, u64> {
        while (d64 != a64 && a64 < C_CHECK_B) {
            i64 d2 = d64 << 1;
            if (d2 <= a64) { d64 = d2 + 1; ++k64; }
            else           { d64 = d2 - a64 + 1; }
            ++a64;
        }
        if (d64 == a64) return {(u64)k64, (u64)(a64 - 1)};
        {
            lock_guard<mutex> lk(cache_mtx);
            auto it = giant_cache.find(d64);
            if (it != giant_cache.end()) {
                cache_hits.fetch_add(1);
                return {(u64)k64 + it->second.first, it->second.second};
            }
        }
        i64 d_key = d64;
        u64 k_rem = 0;
        while (d64 != a64) {
            i64 d2 = d64 << 1;
            if (d2 <= a64) { d64 = d2 + 1; ++k_rem; }
            else           { d64 = d2 - a64 + 1; }
            ++a64;
        }
        u64 A_term = (u64)(a64 - 1);
        {
            lock_guard<mutex> lk(cache_mtx);
            giant_cache[d_key] = {k_rem, A_term};
        }
        cache_misses.fetch_add(1);
        return {(u64)k64 + k_rem, A_term};
    };

    auto worker = [&]() {
        constexpr int L = 8;
        while (true) {
            u32 rcid = next_ch.fetch_add(1);
            if (rcid >= n_ch) break;
            u32 cid = n_ch - 1 - rcid;
            u32 lo = max(2U, cid * CHUNK + 1);
            u32 hi = min(N, (cid + 1) * CHUNK);
            u32 cur_n = hi;

            alignas(32) i64 d[L], a[L], k[L];
            u32 id[L];
            int active = 0;
            for (int i = 0; i < L; ++i) {
                if (cur_n >= lo) {
                    id[i] = cur_n;
                    a[i]  = (i64)cur_n + 1;
                    d[i]  = 1;
                    k[i]  = 0;
                    --cur_n;
                    ++active;
                } else {
                    id[i] = 0; a[i] = 1; d[i] = 1; k[i] = 0;
                }
            }

            while (active > 0) {
#ifdef __AVX2__
                __m256i vd0 = _mm256_load_si256((const __m256i*)(d + 0));
                __m256i va0 = _mm256_load_si256((const __m256i*)(a + 0));
                __m256i vk0 = _mm256_load_si256((const __m256i*)(k + 0));
                __m256i vd1 = _mm256_load_si256((const __m256i*)(d + 4));
                __m256i va1 = _mm256_load_si256((const __m256i*)(a + 4));
                __m256i vk1 = _mm256_load_si256((const __m256i*)(k + 4));
                const __m256i vall1 = _mm256_set1_epi64x(-1);
                const __m256i vone  = _mm256_set1_epi64x(1);
                for (int step = 0; step < 192; ++step) {
                    __m256i eq0   = _mm256_cmpeq_epi64(vd0, va0);
                    __m256i act0  = _mm256_xor_si256(eq0, vall1);
                    __m256i d20   = _mm256_add_epi64(vd0, vd0);
                    __m256i skip0 = _mm256_and_si256(_mm256_cmpgt_epi64(d20, va0), act0);
                    __m256i take0 = _mm256_xor_si256(act0, skip0);
                    __m256i dn0   = _mm256_sub_epi64(_mm256_add_epi64(d20, vone), _mm256_and_si256(va0, skip0));
                    vd0 = _mm256_or_si256(_mm256_and_si256(act0, dn0), _mm256_and_si256(eq0, vd0));
                    va0 = _mm256_sub_epi64(va0, act0);
                    vk0 = _mm256_sub_epi64(vk0, take0);

                    __m256i eq1   = _mm256_cmpeq_epi64(vd1, va1);
                    __m256i act1  = _mm256_xor_si256(eq1, vall1);
                    __m256i d21   = _mm256_add_epi64(vd1, vd1);
                    __m256i skip1 = _mm256_and_si256(_mm256_cmpgt_epi64(d21, va1), act1);
                    __m256i take1 = _mm256_xor_si256(act1, skip1);
                    __m256i dn1   = _mm256_sub_epi64(_mm256_add_epi64(d21, vone), _mm256_and_si256(va1, skip1));
                    vd1 = _mm256_or_si256(_mm256_and_si256(act1, dn1), _mm256_and_si256(eq1, vd1));
                    va1 = _mm256_sub_epi64(va1, act1);
                    vk1 = _mm256_sub_epi64(vk1, take1);
                }
                _mm256_store_si256((__m256i*)(d + 0), vd0);
                _mm256_store_si256((__m256i*)(a + 0), va0);
                _mm256_store_si256((__m256i*)(k + 0), vk0);
                _mm256_store_si256((__m256i*)(d + 4), vd1);
                _mm256_store_si256((__m256i*)(a + 4), va1);
                _mm256_store_si256((__m256i*)(k + 4), vk1);
#else
                for (int step = 0; step < 192; ++step) {
                    for (int i = 0; i < L; ++i) {
                        i64 di = d[i];
                        i64 ai = a[i];
                        i64 act = (i64)(di != ai);
                        i64 d2 = di << 1;
                        i64 take = (i64)(d2 <= ai) & act;
                        i64 skip = act ^ take;
                        d[i] = act ? (d2 + 1 - (skip ? ai : 0)) : di;
                        a[i] = ai + act;
                        k[i] += take;
                    }
                }
#endif
                for (int i = 0; i < L; ++i) {
                    if (id[i] != 0 && a[i] >= C_CHECK_B - 512 && d[i] != a[i]) {
                        auto [k64, a64] = finish_giant_b(d[i], a[i], k[i]);
                        K_arr[id[i]] = k64;
                        A_arr[id[i]] = a64;
                        if (cur_n >= lo) {
                            id[i] = cur_n;
                            a[i]  = (i64)cur_n + 1;
                            d[i]  = 1;
                            k[i]  = 0;
                            --cur_n;
                        } else {
                            id[i] = 0; a[i] = 1; d[i] = 1; k[i] = 0;
                            --active;
                        }
                        continue;
                    }
                    if (id[i] != 0 && d[i] == a[i]) {
                        K_arr[id[i]] = (u64)k[i];
                        A_arr[id[i]] = (u64)(a[i] - 1);
                        if (cur_n >= lo) {
                            id[i] = cur_n;
                            a[i]  = (i64)cur_n + 1;
                            d[i]  = 1;
                            k[i]  = 0;
                            --cur_n;
                        } else {
                            id[i] = 0; a[i] = 1; d[i] = 1; k[i] = 0;
                            --active;
                        }
                    }
                }
            }
        }
    };

    thread tA(worker), tB(worker);
    tA.join(); tB.join();

    u64 tot_upd = 0, tot_k = 0;
    u64 max_k = 0, max_k_n = 0, max_A = 0, max_A_n = 0;
    u64 fnv = 14695981039346656037ULL;
    for (u32 n = 2; n <= N; ++n) {
        u64 k = K_arr[n], A = A_arr[n];
        tot_upd += (A - n);
        tot_k += k;
        fnv_u64_le(fnv, (u64)n);
        fnv_u64_le(fnv, k);
        fnv_u64_le(fnv, A);
        if (k > max_k) { max_k = k; max_k_n = n; }
        if (A > max_A) { max_A = A; max_A_n = n; }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "ENGINE=B N=" << N << " tot_upd=" << tot_upd << " tot_k=" << tot_k
         << " max_k=" << max_k << "@" << max_k_n << " max_A=" << max_A << "@" << max_A_n
         << " fnv=" << hex << setw(16) << setfill('0') << fnv << dec
         << " cache_hits=" << cache_hits.load() << " cache_misses=" << cache_misses.load()
         << " elapsed_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1 - t0).count() << "\n";
    return 0;
}
