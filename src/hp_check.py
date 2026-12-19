"""50-decimal-place mpmath numerical cross-check for Vinroot Conjecture 7.2 bounds.

NOTE: This script is a high-precision numerical cross-check ONLY.
It does NOT prove exactness. Exact verification is performed by
src/verify_zero_float.py (pure-integer/Fraction) and the Lean 4.36.0
kernel proof in lean/VinrootClassical.lean.
"""

import json
import os
import sys
import mpmath as mp

mp.mp.dps = 50


def q_binom_mp(n: int, k: int, x: mp.mpf) -> mp.mpf:
    if k < 0 or k > n:
        return mp.mpf(0)
    if k == 0 or k == n:
        return mp.mpf(1)
    num = mp.mpf(1)
    den = mp.mpf(1)
    for j in range(1, k + 1):
        num *= (x ** (n - k + j) - 1)
        den *= (x ** j - 1)
    return num / den


def c_even(q: mp.mpf) -> mp.mpf:
    return (q ** 4 + 1) / ((q ** 2 - 2) * (q ** 2 + 1))


def c_odd_simp(q: mp.mpf) -> mp.mpf:
    return (2 * q ** 4) / ((q ** 2 - 2) * (q ** 2 + 1))


def c_so(q: mp.mpf) -> mp.mpf:
    return (q ** 6 + q ** 4 - q ** 2 + 1) / ((q ** 2) * (q ** 2 - 2) * (q ** 2 + 1))


def c_go(q: mp.mpf) -> mp.mpf:
    return (q - 1) * (q + 1) * (q ** 3 + q ** 2 - q + 1) / ((q ** 3) * (q ** 2 - 2))


def main() -> int:
    min_gap_so = mp.inf
    min_gap_go = mp.inf
    min_gap_even = mp.inf
    rows = []

    for q_int in [2, 3, 5, 7, 9, 11, 13, 25, 49, 101, 1009]:
        q = mp.mpf(q_int)
        target = ((q + 1) / q) ** 2
        g_so = target - c_so(q)
        g_go = target - c_go(q)
        g_ev = target - c_even(q)
        assert g_so > 0, (q_int, g_so)
        assert g_go > 0, (q_int, g_go)
        assert g_ev > 0, (q_int, g_ev)
        if g_so < min_gap_so:
            min_gap_so = g_so
        if g_go < min_gap_go:
            min_gap_go = g_go
        if g_ev < min_gap_even:
            min_gap_even = g_ev
        if q_int in (2, 3, 5, 7, 11):
            rows.append({
                "q": q_int,
                "target": mp.nstr(target, 12),
                "c_so": mp.nstr(c_so(q), 12),
                "gap_so": mp.nstr(g_so, 12),
                "c_go": mp.nstr(c_go(q), 12),
                "gap_go": mp.nstr(g_go, 12),
                "c_even": mp.nstr(c_even(q), 12),
                "gap_even": mp.nstr(g_ev, 12),
            })

    # Spot-check actual finite sums vs analytic constants at 50 dps
    for q_int in [3, 5, 7]:
        q = mp.mpf(q_int)
        x = q * q
        for n in [2, 4, 6, 8]:
            e_n = sum((q ** (2 * k * (n - k))) * q_binom_mp(n, k, x) for k in range(n + 1))
            assert e_n / (q ** (n * n)) < c_even(q)
            o_n = sum((q ** (2 * k * (n - k + 1))) * q_binom_mp(n, k, x) for k in range(n + 1))
            assert o_n / (q ** (n * n + n)) < c_so(q)
            e_n1 = sum((q ** (2 * k * (n - 1 - k))) * q_binom_mp(n - 1, k, x) for k in range(n))
            go_m = (q - 1) * (e_n + (q ** (n - 1)) * (q ** n + 1) * e_n1)
            assert go_m / (q ** (n * n + 1)) < c_go(q)

    # Check q=2 odd n=3,5,7
    q = mp.mpf(2)
    x = q * q
    for n in [3, 5, 7]:
        e_n = sum((q ** (2 * k * (n - k))) * q_binom_mp(n, k, x) for k in range(n + 1))
        assert e_n / (q ** (n * n - 1)) < c_odd_simp(q)
        o_n = sum((q ** (2 * k * (n - k + 1))) * q_binom_mp(n, k, x) for k in range(n + 1))
        assert o_n / (q ** (n * n + n)) < c_so(q)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hp_summary.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(
            {
                "dps": 50,
                "note": "High-precision numerical cross-check only (not an exact proof).",
                "rows": rows,
                "min_gap_so": mp.nstr(min_gap_so, 12),
                "min_gap_go": mp.nstr(min_gap_go, 12),
                "min_gap_even": mp.nstr(min_gap_even, 12),
            },
            fh,
            indent=2,
        )
        fh.write("\n")

    print("hp_check (50 dps numerical cross-check): PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
