// Clean-Room Independent Minimum Distance Verifier for Additive/Stabilizer QECCs
// Zero shared code with compute/. Supports p in {2, 3, 5, 7}, q = p^m,
// arbitrary F_p-additive and F_q-linear trace-symplectic stabilizer codes.
//
// Input format (stdin or file path argv[1]):
//   Line 1: p m n k d_target r [threads]
//   Line 2: f_0 f_1 ... f_m          (irreducible polynomial f(x) = sum f_j x^j over F_p)
//   Line 3: w_0 ... w_{2n-1}         (optional witness vector? No: r lines follow for H!)
//   Next r lines: 2*n*m integers in [0, p-1] for each row of H in power basis:
//     for qudit i in 0..n-1: (x_{i,0}..x_{i,m-1}, z_{i,0}..z_{i,m-1})
//   Next line: has_witness (0 or 1); if 1, next line is 2*n*m ints for witness L.
//
// Checks performed in exact F_p arithmetic:
//   1. Irreducibility of f(x) over F_p (for m > 1).
//   2. Exact rank(H) == r == m*(n - k) over F_p.
//   3. Exact trace-symplectic commutativity H * Omega_ts * H^T == 0 (mod p).
//   4. Witness L verification (if has_witness == 1):
//      - k >= 1: L in C^{perp_ts} \ C with exact symplectic weight == d_target.
//      - k == 0: L in C \ {0} with exact symplectic weight == d_target.
//   5. Exact deterministic Pivot-Split Syndrome MITM over ALL vectors v in C^{perp_ts} \ {0}
//      of symplectic weight 1 <= wt_s(v) <= d_target - 1:
//      - Reconstructs any collision and checks exact H_eff * v == 0 and membership in C.
//      - Fails immediately if any v in C^{perp_ts} \ C (or C \ {0} for k==0) has wt_s < d_target.
//      - Computes exact d_perp = min(d_target, min wt_s(v in C \ {0} with wt_s < d_target)).
//   6. For small codes (p^(m*(n+k)) <= 2^22), ALSO runs a completely independent
//      brute-force enumeration of ALL vectors in C^{perp_ts} to cross-verify d_actual & d_perp!

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

struct FpPoly {
    int p;
    std::vector<int> c; // c[i] is coeff of x^i
    void trim() {
        while (!c.empty() && c.back() == 0) c.pop_back();
    }
    int deg() const { return static_cast<int>(c.size()) - 1; }
};

int modp(int64_t a, int p) {
    int r = static_cast<int>(a % p);
    return r < 0 ? r + p : r;
}

int pow_mod(int a, int64_t e, int p) {
    int res = 1;
    a = modp(a, p);
    while (e > 0) {
        if (e & 1) res = (res * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return res;
}

int inv_mod(int a, int p) {
    a = modp(a, p);
    if (a == 0) return 0;
    return pow_mod(a, p - 2, p);
}

FpPoly poly_add(const FpPoly& a, const FpPoly& b) {
    int p = a.p;
    FpPoly r{p, std::vector<int>(std::max(a.c.size(), b.c.size()), 0)};
    for (size_t i = 0; i < a.c.size(); ++i) r.c[i] = modp(r.c[i] + a.c[i], p);
    for (size_t i = 0; i < b.c.size(); ++i) r.c[i] = modp(r.c[i] + b.c[i], p);
    r.trim();
    return r;
}

FpPoly poly_sub(const FpPoly& a, const FpPoly& b) {
    int p = a.p;
    FpPoly r{p, std::vector<int>(std::max(a.c.size(), b.c.size()), 0)};
    for (size_t i = 0; i < a.c.size(); ++i) r.c[i] = modp(r.c[i] + a.c[i], p);
    for (size_t i = 0; i < b.c.size(); ++i) r.c[i] = modp(r.c[i] - b.c[i], p);
    r.trim();
    return r;
}

FpPoly poly_mul(const FpPoly& a, const FpPoly& b) {
    int p = a.p;
    if (a.c.empty() || b.c.empty()) return {p, {}};
    FpPoly r{p, std::vector<int>(a.c.size() + b.c.size() - 1, 0)};
    for (size_t i = 0; i < a.c.size(); ++i)
        for (size_t j = 0; j < b.c.size(); ++j)
            r.c[i + j] = (r.c[i + j] + a.c[i] * b.c[j]) % p;
    r.trim();
    return r;
}

FpPoly poly_mod(FpPoly a, const FpPoly& m) {
    int p = a.p;
    int dm = m.deg();
    int inv_lc = inv_mod(m.c.back(), p);
    while (a.deg() >= dm) {
        int shift = a.deg() - dm;
        int factor = (a.c.back() * inv_lc) % p;
        for (int i = 0; i <= dm; ++i) {
            a.c[i + shift] = modp(a.c[i + shift] - factor * m.c[i], p);
        }
        a.trim();
    }
    return a;
}

FpPoly poly_gcd(FpPoly a, FpPoly b) {
    int p = a.p;
    a.trim(); b.trim();
    while (!b.c.empty()) {
        FpPoly r = poly_mod(a, b);
        a = std::move(b);
        b = std::move(r);
    }
    if (!a.c.empty()) {
        int inv_lc = inv_mod(a.c.back(), p);
        for (int& x : a.c) x = (x * inv_lc) % p;
    }
    return a;
}

FpPoly poly_pow_mod(FpPoly base, int64_t exp, const FpPoly& mod) {
    int p = base.p;
    FpPoly res{p, {1}};
    base = poly_mod(base, mod);
    while (exp > 0) {
        if (exp & 1) res = poly_mod(poly_mul(res, base), mod);
        base = poly_mod(poly_mul(base, base), mod);
        exp >>= 1;
    }
    return res;
}

bool is_irreducible(const FpPoly& f) {
    int p = f.p;
    int m = f.deg();
    if (m <= 0) return false;
    if (m == 1) return true;
    // Rabin irreducibility test: x^(p^m) == x mod f, and gcd(x^(p^(m/q)) - x, f) == 1 for prime q | m
    FpPoly x_poly{p, {0, 1}};
    FpPoly cur = x_poly;
    int64_t pm = 1;
    for (int i = 0; i < m; ++i) pm *= p;
    // Check prime divisors of m
    std::vector<int> primes;
    int tmp = m;
    for (int d = 2; d * d <= tmp; ++d) {
        if (tmp % d == 0) {
            primes.push_back(d);
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) primes.push_back(tmp);

    for (int q : primes) {
        int64_t exp = 1;
        for (int i = 0; i < m / q; ++i) exp *= p;
        FpPoly xp = poly_pow_mod(x_poly, exp, f);
        FpPoly diff = poly_sub(xp, x_poly);
        FpPoly g = poly_gcd(f, diff);
        if (g.deg() > 0) return false;
    }
    FpPoly xpm = poly_pow_mod(x_poly, pm, f);
    FpPoly diff = poly_sub(xpm, x_poly);
    return diff.c.empty();
}

// Compute Trace_{F_q / F_p}(alpha^k) for k = 0..2m-2
std::vector<std::vector<int>> compute_trace_gram(int p, int m, const FpPoly& f) {
    std::vector<std::vector<int>> T(m, std::vector<int>(m, 0));
    for (int a = 0; a < m; ++a) {
        for (int b = 0; b < m; ++b) {
            FpPoly u{p, std::vector<int>(a + b + 1, 0)};
            u.c[a + b] = 1;
            u = poly_mod(u, f);
            FpPoly tr{p, {}};
            FpPoly cur = u;
            for (int s = 0; s < m; ++s) {
                tr = poly_add(tr, cur);
                cur = poly_pow_mod(cur, p, f);
            }
            // tr must be a constant in F_p
            if (tr.deg() > 0) {
                std::cerr << "INTERNAL ERROR: Trace not in F_p!\n";
                std::exit(2);
            }
            T[a][b] = tr.c.empty() ? 0 : tr.c[0];
        }
    }
    return T;
}

// Exact F_p RREF of matrix M (rows x cols). Returns rank and pivot columns.
int rref_fp(std::vector<std::vector<int>>& M, int p, std::vector<int>& pivot_cols) {
    int rows = static_cast<int>(M.size());
    int cols = rows > 0 ? static_cast<int>(M[0].size()) : 0;
    pivot_cols.clear();
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (M[i][c] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        std::swap(M[r], M[piv]);
        int inv = inv_mod(M[r][c], p);
        for (int j = c; j < cols; ++j) M[r][j] = (M[r][j] * inv) % p;
        for (int i = 0; i < rows; ++i) {
            if (i != r && M[i][c] != 0) {
                int factor = M[i][c];
                for (int j = c; j < cols; ++j) {
                    M[i][j] = modp(M[i][j] - factor * M[r][j], p);
                }
            }
        }
        pivot_cols.push_back(c);
        ++r;
    }
    return r;
}

bool in_rowspan(const std::vector<std::vector<int>>& RREF, const std::vector<int>& pcols,
                const std::vector<int>& v, int p) {
    std::vector<int> rem = v;
    int r = static_cast<int>(pcols.size());
    int cols = static_cast<int>(v.size());
    for (int i = 0; i < r; ++i) {
        int pc = pcols[i];
        if (rem[pc] != 0) {
            int f = rem[pc];
            for (int j = pc; j < cols; ++j) {
                rem[j] = modp(rem[j] - f * RREF[i][j], p);
            }
        }
    }
    for (int x : rem) if (x != 0) return false;
    return true;
}

int symplectic_weight(const std::vector<int>& v, int n, int m) {
    int w = 0;
    int stride = 2 * m;
    for (int i = 0; i < n; ++i) {
        bool nz = false;
        for (int j = 0; j < stride; ++j) {
            if (v[i * stride + j] != 0) { nz = true; break; }
        }
        if (nz) ++w;
    }
    return w;
}

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct U128Hash {
    size_t operator()(__uint128_t x) const noexcept {
        uint64_t lo = static_cast<uint64_t>(x);
        uint64_t hi = static_cast<uint64_t>(x >> 64);
        return static_cast<size_t>(splitmix64(lo ^ splitmix64(hi)));
    }
};

struct FastSyn {
    int p;
    int r;
    int nwords; // number of uint64_t words (at most 16 -> r <= 256 for p!=2, r <= 1024 for p==2)
    uint64_t even_bias = 0;
    uint64_t odd_bias = 0;
    uint64_t last_even_mask = 0;
    uint64_t last_odd_mask = 0;

    void init(int p_, int r_) {
        p = p_;
        r = r_;
        if (p == 2) {
            nwords = (r + 63) / 64;
        } else {
            nwords = (r + 15) / 16; // 16 4-bit nibbles per uint64_t
            even_bias = (16ULL - p) * 0x0101010101010101ULL;
            odd_bias  = (16ULL - p) * 0x1010101010101010ULL;
        }
    }

    int words() const { return nwords; }

    void encode(const std::vector<int>& vec, uint64_t* out) const {
        for (int w = 0; w < nwords; ++w) out[w] = 0;
        if (p == 2) {
            for (int j = 0; j < r; ++j) {
                if (vec[j]) out[j >> 6] |= (1ULL << (j & 63));
            }
        } else {
            for (int j = 0; j < r; ++j) {
                out[j >> 4] |= (static_cast<uint64_t>(vec[j]) << ((j & 15) * 4));
            }
        }
    }

    std::vector<int> decode(const uint64_t* in) const {
        std::vector<int> vec(r, 0);
        if (p == 2) {
            for (int j = 0; j < r; ++j) vec[j] = static_cast<int>((in[j >> 6] >> (j & 63)) & 1ULL);
        } else {
            for (int j = 0; j < r; ++j) vec[j] = static_cast<int>((in[j >> 4] >> ((j & 15) * 4)) & 0xFULL);
        }
        return vec;
    }

    inline void add(const uint64_t* a, const uint64_t* b, uint64_t* out) const {
        if (p == 2) {
            for (int w = 0; w < nwords; ++w) out[w] = a[w] ^ b[w];
            return;
        }
        const uint64_t even_mask = 0x0F0F0F0F0F0F0F0FULL;
        const uint64_t odd_mask  = 0xF0F0F0F0F0F0F0F0ULL;
        for (int w = 0; w < nwords; ++w) {
            uint64_t ae = a[w] & even_mask;
            uint64_t be = b[w] & even_mask;
            uint64_t se = ae + be;
            uint64_t ce = (se + even_bias) & 0x1010101010101010ULL;
            uint64_t re = se - (ce >> 4) * static_cast<uint64_t>(p);

            uint64_t ao = (a[w] >> 4) & even_mask;
            uint64_t bo = (b[w] >> 4) & even_mask;
            uint64_t so = ao + bo;
            uint64_t co = (so + even_bias) & 0x1010101010101010ULL;
            uint64_t ro = so - (co >> 4) * static_cast<uint64_t>(p);

            out[w] = re | (ro << 4);
        }
        (void)odd_mask;
    }

    inline void neg(const uint64_t* a, uint64_t* out) const {
        if (p == 2) {
            for (int w = 0; w < nwords; ++w) out[w] = a[w];
            return;
        }
        for (int w = 0; w < nwords; ++w) {
            uint64_t res = 0;
            uint64_t x = a[w];
            for (int k = 0; k < 16; ++k) {
                uint64_t d = (x >> (k * 4)) & 0xFULL;
                uint64_t nd = d ? (p - d) : 0;
                res |= (nd << (k * 4));
            }
            out[w] = res;
        }
    }

    inline void scale(const uint64_t* a, int c, uint64_t* out) const {
        if (p == 2) {
            for (int w = 0; w < nwords; ++w) out[w] = c ? a[w] : 0;
            return;
        }
        for (int w = 0; w < nwords; ++w) {
            uint64_t res = 0;
            uint64_t x = a[w];
            for (int k = 0; k < 16; ++k) {
                uint64_t d = (x >> (k * 4)) & 0xFULL;
                uint64_t sd = (d * static_cast<uint64_t>(c)) % static_cast<uint64_t>(p);
                res |= (sd << (k * 4));
            }
            out[w] = res;
        }
    }

    inline bool is_zero(const uint64_t* a) const {
        for (int w = 0; w < nwords; ++w) if (a[w] != 0) return false;
        return true;
    }

    inline uint64_t hash64(const uint64_t* a) const {
        uint64_t h = 0x243f6a8885a308d3ULL;
        for (int w = 0; w < nwords; ++w) {
            h = splitmix64(h ^ a[w]);
        }
        return h;
    }

    // For exact 1-word packing when bits fit:
    // Note for p!=2, 16 nibbles = 64 bits; if r <= 14, 56 bits!
    // Even better: if we pack base-p into uint64_t when p^r < 2^55, or p==2 && r<=55,
    // wait: for SWAR speed, we ALWAYS compute in FastSyn words, and ONLY pack hash/key into 56 bits!
    // If exact_key_fits_u56 (p==2 && r<=55, or p==3 && r<=34, or p==5 && r<=23, or p==7 && r<=19),
    // we pack into a lossless 55-bit ID (ZERO false positives)!
    // If not, we use 55-bit hash64 AND verify every hit during the batch re-scan!
    bool exact_u55() const {
        if (p == 2) return r <= 55;
        if (p == 3) return r <= 34;
        if (p == 5) return r <= 23;
        if (p == 7) return r <= 19;
        return false;
    }

    bool exact_u119() const {
        if (p == 2) return r <= 119;
        if (p == 3) return r <= 75;
        if (p == 5) return r <= 51;
        if (p == 7) return r <= 42;
        return false;
    }

    __uint128_t key119(const uint64_t* a) const {
        if (p == 2 && r <= 119) {
            __uint128_t k = a[0];
            if (r > 64) k |= (static_cast<__uint128_t>(a[1]) << 64);
            return k & ((static_cast<__uint128_t>(1) << 119) - 1);
        }
        if (exact_u119()) {
            __uint128_t k = 0;
            __uint128_t mult = 1;
            for (int j = 0; j < r; ++j) {
                uint64_t d = (a[j >> 4] >> ((j & 15) * 4)) & 0xFULL;
                k += static_cast<__uint128_t>(d) * mult;
                mult *= static_cast<__uint128_t>(p);
            }
            return k;
        }
        return 0;
    }

    uint64_t key55(const uint64_t* a) const {
        if (p == 2 && r <= 55) {
            return a[0] & ((1ULL << 55) - 1ULL);
        }
        if (exact_u55()) {
            uint64_t k = 0;
            uint64_t mult = 1;
            for (int j = 0; j < r; ++j) {
                uint64_t d = (a[j >> 4] >> ((j & 15) * 4)) & 0xFULL;
                k += d * mult;
                mult *= static_cast<uint64_t>(p);
            }
            return k;
        }
        return hash64(a) & ((1ULL << 55) - 1ULL);
    }
};

static inline uint64_t splitmix128(__uint128_t x) {
    uint64_t lo = static_cast<uint64_t>(x);
    uint64_t hi = static_cast<uint64_t>(x >> 64);
    return splitmix64(lo ^ splitmix64(hi));
}

// Slot encoding in 64-bit open-addressed table:
// bits [0..7]:   max_coord + 1 (1..255; 0 means EMPTY slot!)
// bits [8..62]:  55-bit syndrome key55
// bit 63:        unused (0)
static inline uint64_t make_slot(uint64_t k55, uint8_t max_coord) {
    return (k55 << 8) | static_cast<uint64_t>(max_coord + 1);
}
static inline uint64_t slot_k55(uint64_t slot) { return slot >> 8; }
static inline uint8_t slot_max_coord(uint64_t slot) { return static_cast<uint8_t>((slot & 0xFFULL) - 1); }

static inline __uint128_t make_slot128(__uint128_t k119, uint8_t max_coord) {
    return (k119 << 8) | static_cast<__uint128_t>(max_coord + 1);
}
static inline __uint128_t slot128_k119(__uint128_t slot) { return slot >> 8; }
static inline uint8_t slot128_max_coord(__uint128_t slot) { return static_cast<uint8_t>((slot & 0xFF) - 1); }

struct HitRecord {
    __uint128_t target_key;
    std::vector<int> vec_R; // full length 2*n*m vector for E_R (or empty for insertion collision)
    int scale_c;            // c such that c * E_L^* + E_R in C^perp (or E_L - c * E_L^* in C)
    uint8_t min_coord_R;    // upper bound (strict: max_coord(E_L) < min_coord_R; for insertion <= max_coord_L)
    bool is_insertion;
    std::vector<int> vec_L_ins;
};

} // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::istream* in = &std::cin;
    std::ifstream fin;
    if (argc >= 2) {
        fin.open(argv[1]);
        if (!fin) {
            std::cerr << "FAIL: cannot open input file " << argv[1] << "\n";
            return 2;
        }
        in = &fin;
    }

    int p, m, n, k, d_target, r;
    int threads = 2;
    if (!(*in >> p >> m >> n >> k >> d_target >> r)) {
        std::cerr << "FAIL: bad header\n";
        return 2;
    }
    if (p != 2 && p != 3 && p != 5 && p != 7) {
        std::cerr << "FAIL: unsupported prime p=" << p << "\n";
        return 2;
    }
    if (m < 1 || n < 1 || k < 0 || k > n || d_target < 1 || r != m * (n - k)) {
        std::cerr << "FAIL: invalid parameters p=" << p << " m=" << m << " n=" << n
                  << " k=" << k << " d=" << d_target << " r=" << r << "\n";
        return 2;
    }
    if (n > 250) {
        std::cerr << "FAIL: n=" << n << " exceeds 8-bit coord limit 250\n";
        return 2;
    }
    if (argc >= 3) threads = std::max(1, std::min(4, std::atoi(argv[2])));

    FpPoly f{p, std::vector<int>(m + 1, 0)};
    for (int j = 0; j <= m; ++j) {
        if (!(*in >> f.c[j])) { std::cerr << "FAIL: bad poly\n"; return 2; }
        f.c[j] = modp(f.c[j], p);
    }
    f.trim();
    if (f.deg() != m || !is_irreducible(f)) {
        std::cerr << "FAIL: field polynomial not irreducible of degree " << m << "\n";
        return 2;
    }

    const int cols = 2 * n * m;
    std::vector<std::vector<int>> H(r, std::vector<int>(cols, 0));
    for (int row = 0; row < r; ++row) {
        for (int col = 0; col < cols; ++col) {
            int val;
            if (!(*in >> val)) { std::cerr << "FAIL: truncated matrix\n"; return 2; }
            H[row][col] = modp(val, p);
        }
    }

    int has_witness = 0;
    std::vector<int> witness;
    if (*in >> has_witness) {
        if (has_witness == 1) {
            witness.resize(cols);
            for (int col = 0; col < cols; ++col) {
                int val;
                if (!(*in >> val)) { std::cerr << "FAIL: truncated witness\n"; return 2; }
                witness[col] = modp(val, p);
            }
        }
    }

    // 1. Exact rank check over F_p
    std::vector<std::vector<int>> H_rref = H;
    std::vector<int> H_pcols;
    int actual_rank = rref_fp(H_rref, p, H_pcols);
    if (actual_rank != r) {
        std::cerr << "FAIL: rank(H)=" << actual_rank << " != expected " << r << "\n";
        return 1;
    }

    // 2. Exact Trace-Symplectic Gram matrix and H_eff construction
    auto T = compute_trace_gram(p, m, f);
    // H_eff[row][col] gives trace-symplectic dot product H_eff * v^T == 0 (mod p)
    std::vector<std::vector<int>> H_eff(r, std::vector<int>(cols, 0));
    for (int row = 0; row < r; ++row) {
        for (int i = 0; i < n; ++i) {
            int base = i * 2 * m;
            for (int b = 0; b < m; ++b) {
                int sx = 0, sz = 0;
                for (int a = 0; a < m; ++a) {
                    sx = (sx + H[row][base + a] * T[a][b]) % p;
                    sz = (sz + H[row][base + m + a] * T[a][b]) % p;
                }
                H_eff[row][base + b] = modp(-sz, p);     // coeff of x'_{i,b}
                H_eff[row][base + m + b] = modp(sx, p);  // coeff of z'_{i,b}
            }
        }
    }

    // 3. Exact commutativity H * Omega * H^T == 0 (mod p)
    for (int a = 0; a < r; ++a) {
        for (int b = a; b < r; ++b) {
            int dot = 0;
            for (int col = 0; col < cols; ++col) {
                dot = (dot + H_eff[a][col] * H[b][col]) % p;
            }
            if (dot != 0) {
                std::cerr << "FAIL: non-commuting stabilizer rows (" << a << ", " << b << ") dot=" << dot << "\n";
                return 1;
            }
        }
    }

    auto in_C_perp = [&](const std::vector<int>& v) -> bool {
        for (int row = 0; row < r; ++row) {
            int dot = 0;
            for (int col = 0; col < cols; ++col) {
                if (v[col]) dot = (dot + H_eff[row][col] * v[col]) % p;
            }
            if (dot != 0) return false;
        }
        return true;
    };

    // 4. Witness check (upper bound d <= d_target)
    if (has_witness == 1) {
        int wt = symplectic_weight(witness, n, m);
        if (wt != d_target) {
            std::cerr << "FAIL: witness weight=" << wt << " != d_target=" << d_target << "\n";
            return 1;
        }
        if (!in_C_perp(witness)) {
            std::cerr << "FAIL: witness not in C^perp\n";
            return 1;
        }
        bool is_in_C = in_rowspan(H_rref, H_pcols, witness, p);
        if (k >= 1 && is_in_C) {
            std::cerr << "FAIL: witness is in stabilizer C for k=" << k << "\n";
            return 1;
        }
        if (k == 0 && !is_in_C) {
            std::cerr << "FAIL: k=0 witness not in C\n";
            return 1;
        }
    }

    if (d_target <= 1) {
        std::cout << "PASS p=" << p << " m=" << m << " n=" << n << " k=" << k
                  << " d_actual=" << d_target << " d_perp=" << d_target << " pure=1\n";
        return 0;
    }

    if (r == 0) {
        std::cerr << "FAIL: r=0 (C={0}) implies d=1 < d_target=" << d_target << "\n";
        return 1;
    }

    // 5. Build FastSyn and per-qudit nonzero value table
    // Wait: we use H_eff directly (or RREF of H_eff? Note H_eff has same nullspace!).
    // Using RREF of H_eff guarantees minimal syndrome dimension r!
    std::vector<std::vector<int>> Heff_rref = H_eff;
    std::vector<int> Heff_pcols;
    int eff_rank = rref_fp(Heff_rref, p, Heff_pcols);
    if (eff_rank != r) {
        std::cerr << "FAIL: rank(H_eff)=" << eff_rank << " != " << r << "\n";
        return 1;
    }

    FastSyn FS;
    FS.init(p, r);
    const int NW = FS.words();
    if (NW > 16) {
        std::cerr << "FAIL: r=" << r << " exceeds max syndrome words\n";
        return 2;
    }

    // Enumerate all nonzero F_p^(2m) single-qudit values
    int q2 = 1;
    for (int j = 0; j < 2 * m; ++j) q2 *= p;
    std::vector<std::vector<int>> qudit_vals(q2, std::vector<int>(2 * m, 0));
    std::vector<uint8_t> qudit_lead(q2, 0);
    for (int id = 1; id < q2; ++id) {
        int tmp = id;
        for (int j = 0; j < 2 * m; ++j) {
            qudit_vals[id][j] = tmp % p;
            tmp /= p;
        }
        for (int j = 0; j < 2 * m; ++j) {
            if (qudit_vals[id][j] != 0) {
                qudit_lead[id] = static_cast<uint8_t>(qudit_vals[id][j]);
                break;
            }
        }
    }

    // Precompute single-qudit syndrome table: syn_table[i * q2 + id][0..NW-1]
    std::vector<uint64_t> syn_table(static_cast<size_t>(n) * q2 * NW, 0);
    {
        std::vector<int> svec(r, 0);
        for (int i = 0; i < n; ++i) {
            int base = i * 2 * m;
            for (int id = 1; id < q2; ++id) {
                for (int row = 0; row < r; ++row) {
                    int acc = 0;
                    for (int j = 0; j < 2 * m; ++j) {
                        if (qudit_vals[id][j]) acc = (acc + Heff_rref[row][base + j] * qudit_vals[id][j]) % p;
                    }
                    svec[row] = acc;
                }
                FS.encode(svec, &syn_table[(static_cast<size_t>(i) * q2 + id) * NW]);
            }
        }
    }

    const int max_w = d_target - 1;
    const int t_lo = max_w / 2;
    const int t_hi = max_w - t_lo; // >= t_lo

    // Exact combinatorial count for L (normalized mod F_p^*, weight 1..t_lo)
    auto binom = [](int nn, int kk) -> uint64_t {
        if (kk < 0 || kk > nn) return 0;
        uint64_t res = 1;
        for (int i = 1; i <= kk; ++i) res = res * (nn - i + 1) / i;
        return res;
    };
    uint64_t total_L = 0;
    {
        uint64_t q2m1 = static_cast<uint64_t>(q2 - 1);
        uint64_t pw = 1;
        for (int w = 1; w <= t_lo; ++w) {
            pw *= q2m1;
            total_L += binom(n, w) * (pw / static_cast<uint64_t>(p - 1));
        }
    }

    int d_perp_min = d_target;
    std::atomic<bool> failed{false};
    std::string fail_msg;
    std::mutex hit_mtx;
    std::vector<HitRecord> hits;
    std::unordered_set<__uint128_t, U128Hash> needed_keys;
    bool exact55 = FS.exact_u55();
    bool exact119 = FS.exact_u119();
    if (!exact55 && !exact119) {
        std::cerr << "FAIL: r=" << r << " for p=" << p << " exceeds 119-bit lossless key limit\n";
        return 2;
    }

    auto compute_exact_key = [&](const uint64_t* syn) -> __uint128_t {
        if (exact55) return static_cast<__uint128_t>(FS.key55(syn));
        return FS.key119(syn);
    };

    auto check_candidate_vec = [&](const std::vector<int>& v) {
        if (failed.load(std::memory_order_relaxed)) return;
        int wt = symplectic_weight(v, n, m);
        if (wt == 0 || wt >= d_target) return;
        if (!in_C_perp(v)) return;
        bool inC = in_rowspan(H_rref, H_pcols, v, p);
        std::lock_guard<std::mutex> lk(hit_mtx);
        if (failed.load(std::memory_order_relaxed)) return;
        if (k == 0 || !inC) {
            failed.store(true);
            std::ostringstream oss;
            oss << "FAIL: found low-weight " << (k == 0 ? "stabilizer" : "logical")
                << " error of weight " << wt << " < d_target=" << d_target;
            fail_msg = oss.str();
        } else {
            if (wt < d_perp_min) d_perp_min = wt;
        }
    };

    // Build open-addressed hash table if t_lo >= 1
    size_t ht_size = 1024;
    if (t_lo >= 1) {
        while (ht_size < total_L * 100 / 80 + 16) ht_size <<= 1;
    }
    std::vector<uint64_t> ht64((t_lo >= 1 && exact55) ? ht_size : 1, 0);
    std::vector<__uint128_t> ht128((t_lo >= 1 && !exact55) ? ht_size : 1, 0);
    const size_t ht_mask = ht_size - 1;

    auto ht_lookup = [&](__uint128_t key, uint8_t& out_maxc) -> bool {
        if (exact55) {
            uint64_t k55 = static_cast<uint64_t>(key);
            size_t idx = static_cast<size_t>(splitmix64(k55)) & ht_mask;
            while (true) {
                uint64_t s = ht64[idx];
                if (s == 0) return false;
                if (slot_k55(s) == k55) {
                    out_maxc = slot_max_coord(s);
                    return true;
                }
                idx = (idx + 1) & ht_mask;
            }
        } else {
            size_t idx = static_cast<size_t>(splitmix128(key)) & ht_mask;
            while (true) {
                __uint128_t s = ht128[idx];
                if (s == 0) return false;
                if (slot128_k119(s) == key) {
                    out_maxc = slot128_max_coord(s);
                    return true;
                }
                idx = (idx + 1) & ht_mask;
            }
        }
    };

    auto ht_insert = [&](__uint128_t key, uint8_t max_coord) {
        if (exact55) {
            uint64_t k55 = static_cast<uint64_t>(key);
            size_t idx = static_cast<size_t>(splitmix64(k55)) & ht_mask;
            while (true) {
                uint64_t s = ht64[idx];
                if (s == 0) {
                    ht64[idx] = make_slot(k55, max_coord);
                    return;
                }
                if (slot_k55(s) == k55) {
                    if (max_coord < slot_max_coord(s)) {
                        ht64[idx] = make_slot(k55, max_coord);
                    }
                    return;
                }
                idx = (idx + 1) & ht_mask;
            }
        } else {
            size_t idx = static_cast<size_t>(splitmix128(key)) & ht_mask;
            while (true) {
                __uint128_t s = ht128[idx];
                if (s == 0) {
                    ht128[idx] = make_slot128(key, max_coord);
                    return;
                }
                if (slot128_k119(s) == key) {
                    if (max_coord < slot128_max_coord(s)) {
                        ht128[idx] = make_slot128(key, max_coord);
                    }
                    return;
                }
                idx = (idx + 1) & ht_mask;
            }
        }
    };

    // Enumerate L in strictly increasing order of max_coord!
    uint64_t count_L_checked = 0;
    if (t_lo >= 1) {
        uint64_t scaled_syn[16];
        std::vector<int> pos(t_lo), val(t_lo);

        auto build_vec_from_pv = [&](int len, const int* p_arr, const int* v_arr) {
            std::vector<int> full(cols, 0);
            for (int t = 0; t < len; ++t) {
                int base = p_arr[t] * 2 * m;
                for (int j = 0; j < 2 * m; ++j) full[base + j] = qudit_vals[v_arr[t]][j];
            }
            return full;
        };

        for (int maxc = 0; maxc < n && !failed.load(); ++maxc) {
            for (int w = 1; w <= std::min(t_lo, maxc + 1) && !failed.load(); ++w) {
                pos[w - 1] = maxc;
                auto rec_L = [&](auto& self, int idx, int start_p) -> void {
                    if (failed.load()) return;
                    if (idx == w - 1) {
                        auto rec_V = [&](auto& selfV, int vi, const uint64_t* cur_syn) -> void {
                            if (failed.load()) return;
                            if (vi == w) {
                                ++count_L_checked;
                                if (FS.is_zero(cur_syn)) {
                                    auto fv = build_vec_from_pv(w, pos.data(), val.data());
                                    check_candidate_vec(fv);
                                    return;
                                }
                                __uint128_t ek = compute_exact_key(cur_syn);
                                bool collided = false;
                                for (int c = 1; c < p; ++c) {
                                    FS.scale(cur_syn, c, scaled_syn);
                                    __uint128_t ck = compute_exact_key(scaled_syn);
                                    uint8_t existing_mc = 0;
                                    if (ht_lookup(ck, existing_mc)) {
                                        collided = true;
                                        HitRecord hr;
                                        hr.target_key = ck;
                                        hr.scale_c = c;
                                        hr.min_coord_R = existing_mc;
                                        hr.is_insertion = true;
                                        hr.vec_L_ins = build_vec_from_pv(w, pos.data(), val.data());
                                        hits.push_back(std::move(hr));
                                        needed_keys.insert(ck);
                                        break;
                                    }
                                }
                                if (!collided) ht_insert(ek, static_cast<uint8_t>(maxc));
                                return;
                            }
                            int p_i = pos[vi];
                            for (int id = 1; id < q2; ++id) {
                                if (vi == 0 && qudit_lead[id] != 1) continue; // normalize mod F_p^*!
                                val[vi] = id;
                                uint64_t next_syn[16];
                                FS.add(cur_syn, &syn_table[(static_cast<size_t>(p_i) * q2 + id) * NW], next_syn);
                                selfV(selfV, vi + 1, next_syn);
                            }
                        };
                        uint64_t zero_syn[16] = {0};
                        rec_V(rec_V, 0, zero_syn);
                        return;
                    }
                    for (int p_i = start_p; p_i <= maxc - (w - 1 - idx); ++p_i) {
                        pos[idx] = p_i;
                        self(self, idx + 1, p_i + 1);
                    }
                };
                rec_L(rec_L, 0, 0);
            }
        }
    }

    // 6. Parallel Query Phase: enumerate E_R (normalized mod F_p^*) of weight 1..t_hi
    std::atomic<int> next_pR{0};
    std::atomic<uint64_t> count_R_checked{0};

    auto worker_R = [&]() {
        std::vector<int> pos(t_hi), val(t_hi);
        uint64_t neg_syn[16], probe_syn[16];

        auto build_vec_from_pv = [&](int len, const int* p_arr, const int* v_arr) {
            std::vector<int> full(cols, 0);
            for (int t = 0; t < len; ++t) {
                int base = p_arr[t] * 2 * m;
                for (int j = 0; j < 2 * m; ++j) full[base + j] = qudit_vals[v_arr[t]][j];
            }
            return full;
        };

        while (!failed.load(std::memory_order_relaxed)) {
            int pR = next_pR.fetch_add(1);
            if (pR >= n) break;
            uint64_t local_R = 0;

            for (int w = 1; w <= std::min(t_hi, n - pR) && !failed.load(std::memory_order_relaxed); ++w) {
                pos[0] = pR;
                auto rec_pos = [&](auto& self, int idx, int start_p) -> void {
                    if (failed.load(std::memory_order_relaxed)) return;
                    if (idx == w) {
                        auto rec_val = [&](auto& selfV, int vi, const uint64_t* cur_syn) -> void {
                            if (failed.load(std::memory_order_relaxed)) return;
                            if (vi == w) {
                                ++local_R;
                                if (FS.is_zero(cur_syn)) {
                                    auto fv = build_vec_from_pv(w, pos.data(), val.data());
                                    check_candidate_vec(fv);
                                    return;
                                }
                                if (t_lo >= 1 && pR > 0) {
                                    FS.neg(cur_syn, neg_syn);
                                    for (int c = 1; c < p; ++c) {
                                        FS.scale(neg_syn, c, probe_syn);
                                        __uint128_t ek = compute_exact_key(probe_syn);
                                        uint8_t mc = 0;
                                        if (ht_lookup(ek, mc) && mc < static_cast<uint8_t>(pR)) {
                                            HitRecord hr;
                                            hr.target_key = ek;
                                            hr.scale_c = inv_mod(c, p);
                                            hr.min_coord_R = static_cast<uint8_t>(pR);
                                            hr.is_insertion = false;
                                            hr.vec_R = build_vec_from_pv(w, pos.data(), val.data());
                                            std::lock_guard<std::mutex> lk(hit_mtx);
                                            hits.push_back(std::move(hr));
                                            needed_keys.insert(ek);
                                        }
                                    }
                                }
                                return;
                            }
                            int pi = pos[vi];
                            for (int id = 1; id < q2; ++id) {
                                if (vi == 0 && qudit_lead[id] != 1) continue;
                                val[vi] = id;
                                uint64_t next_syn[16];
                                FS.add(cur_syn, &syn_table[(static_cast<size_t>(pi) * q2 + id) * NW], next_syn);
                                selfV(selfV, vi + 1, next_syn);
                            }
                        };
                        uint64_t zero_syn[16] = {0};
                        rec_val(rec_val, 0, zero_syn);
                        return;
                    }
                    for (int pi = start_p; pi <= n - (w - idx); ++pi) {
                        pos[idx] = pi;
                        self(self, idx + 1, pi + 1);
                    }
                };
                rec_pos(rec_pos, 1, pR + 1);
            }
            count_R_checked.fetch_add(local_R, std::memory_order_relaxed);
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker_R);
    for (auto& th : pool) th.join();

    // 7. Batch-resolve any needed_keys hits
    if (!hits.empty() && !failed.load() && t_lo >= 1) {
        std::unordered_map<__uint128_t, std::vector<int>, U128Hash> resolved_L;
        std::vector<int> pos(t_lo), val(t_lo);
        auto build_vec_from_pv = [&](int len, const int* p_arr, const int* v_arr) {
            std::vector<int> full(cols, 0);
            for (int t = 0; t < len; ++t) {
                int base = p_arr[t] * 2 * m;
                for (int j = 0; j < 2 * m; ++j) full[base + j] = qudit_vals[v_arr[t]][j];
            }
            return full;
        };
        for (int maxc = 0; maxc < n && resolved_L.size() < needed_keys.size(); ++maxc) {
            for (int w = 1; w <= std::min(t_lo, maxc + 1); ++w) {
                pos[w - 1] = maxc;
                auto rec_L = [&](auto& self, int idx, int start_p) -> void {
                    if (idx == w - 1) {
                        auto rec_V = [&](auto& selfV, int vi, const uint64_t* cur_syn) -> void {
                            if (vi == w) {
                                __uint128_t ek = compute_exact_key(cur_syn);
                                if (needed_keys.count(ek) && !resolved_L.count(ek)) {
                                    resolved_L[ek] = build_vec_from_pv(w, pos.data(), val.data());
                                }
                                return;
                            }
                            int pi = pos[vi];
                            for (int id = 1; id < q2; ++id) {
                                if (vi == 0 && qudit_lead[id] != 1) continue;
                                val[vi] = id;
                                uint64_t next_syn[16];
                                FS.add(cur_syn, &syn_table[(static_cast<size_t>(pi) * q2 + id) * NW], next_syn);
                                selfV(selfV, vi + 1, next_syn);
                            }
                        };
                        uint64_t zero_syn[16] = {0};
                        rec_V(rec_V, 0, zero_syn);
                        return;
                    }
                    for (int pi = start_p; pi <= maxc - (w - 1 - idx); ++pi) {
                        pos[idx] = pi;
                        self(self, idx + 1, pi + 1);
                    }
                };
                rec_L(rec_L, 0, 0);
            }
        }

        for (const auto& hr : hits) {
            if (failed.load()) break;
            auto it = resolved_L.find(hr.target_key);
            if (it == resolved_L.end()) {
                std::cerr << "INTERNAL ERROR: unresolved exact key\n";
                return 2;
            }
            const auto& baseL = it->second;
            std::vector<int> comb(cols, 0);
            if (hr.is_insertion) {
                int inv_c = inv_mod(hr.scale_c, p);
                for (int j = 0; j < cols; ++j) {
                    comb[j] = modp(hr.vec_L_ins[j] - inv_c * baseL[j], p);
                }
            } else {
                for (int j = 0; j < cols; ++j) {
                    comb[j] = modp(hr.scale_c * baseL[j] + hr.vec_R[j], p);
                }
            }
            check_candidate_vec(comb);
        }
    }

    if (failed.load()) {
        std::cerr << fail_msg << "\n";
        return 1;
    }

    // 8. Independent Brute-Force Cross-Check for small C^perp (p^(m*(n+k)) <= 2^22)
    int dim_perp = m * (n + k);
    double perp_size = 1.0;
    for (int i = 0; i < dim_perp; ++i) perp_size *= p;
    if (perp_size <= 4194304.0) {
        // Compute nullspace basis of H_eff directly over F_p
        std::vector<int> non_pivots;
        std::vector<bool> is_piv(cols, false);
        for (int pc : Heff_pcols) is_piv[pc] = true;
        for (int c = 0; c < cols; ++c) if (!is_piv[c]) non_pivots.push_back(c);

        int null_dim = static_cast<int>(non_pivots.size());
        std::vector<std::vector<int>> G_perp(null_dim, std::vector<int>(cols, 0));
        for (int b = 0; b < null_dim; ++b) {
            int free_c = non_pivots[b];
            G_perp[b][free_c] = 1;
            for (int row = 0; row < r; ++row) {
                if (Heff_rref[row][free_c] != 0) {
                    G_perp[b][Heff_pcols[row]] = modp(-Heff_rref[row][free_c], p);
                }
            }
        }
        int bf_d_actual = n + 1;
        int bf_d_perp = n + 1;
        uint64_t total_bf = 1;
        for (int i = 0; i < null_dim; ++i) total_bf *= p;
        std::vector<int> coeffs(null_dim, 0);
        std::vector<int> vec(cols, 0);
        for (uint64_t idx = 1; idx < total_bf; ++idx) {
            // Increment coeffs in base p
            int carry = 1;
            for (int b = 0; b < null_dim && carry; ++b) {
                coeffs[b] += carry;
                if (coeffs[b] >= p) { coeffs[b] = 0; carry = 1; }
                else carry = 0;
            }
            std::fill(vec.begin(), vec.end(), 0);
            for (int b = 0; b < null_dim; ++b) {
                if (coeffs[b]) {
                    int cb = coeffs[b];
                    for (int c = 0; c < cols; ++c) {
                        if (G_perp[b][c]) vec[c] = (vec[c] + cb * G_perp[b][c]) % p;
                    }
                }
            }
            int wt = symplectic_weight(vec, n, m);
            if (wt < bf_d_perp) bf_d_perp = wt;
            bool inC = in_rowspan(H_rref, H_pcols, vec, p);
            if (k == 0 || !inC) {
                if (wt < bf_d_actual) bf_d_actual = wt;
            }
        }
        if (has_witness == 1 && bf_d_actual != d_target) {
            std::cerr << "FAIL (BF cross-check): bf_d_actual=" << bf_d_actual << " != " << d_target << "\n";
            return 1;
        }
        if (bf_d_actual < d_target) {
            std::cerr << "FAIL (BF cross-check): bf_d_actual=" << bf_d_actual << " < " << d_target << "\n";
            return 1;
        }
        if (std::min(d_target, bf_d_perp) != d_perp_min) {
            std::cerr << "FAIL (BF cross-check): d_perp mismatch " << bf_d_perp << " vs " << d_perp_min << "\n";
            return 1;
        }
    }

    std::cout << "PASS p=" << p << " m=" << m << " n=" << n << " k=" << k
              << " d_actual=" << d_target << " d_perp=" << d_perp_min
              << " pure=" << (d_perp_min == d_target ? 1 : 0)
              << " checked_L=" << count_L_checked
              << " checked_R=" << count_R_checked.load() << "\n";
    return 0;
}
