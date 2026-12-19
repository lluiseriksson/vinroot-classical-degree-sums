"""Pure-stdlib zero-float exact verifier for Vinroot Conjecture 7.2
for connected classical groups with connected center.

Uses exclusively Python integers and exact Fraction arithmetic.
No floating-point constants, operations, or imports are used anywhere.
"""

from fractions import Fraction
import json
import os
import sys


ALL_Q = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 49, 101]
ODD_Q = [3, 5, 7, 9, 11, 13, 25, 27, 49, 101]
N_MAX = 15


def q_binom(n: int, k: int, x: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_x as an integer."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for j in range(1, k + 1):
        num *= (x ** (n - k + j) - 1)
        den *= (x ** j - 1)
    assert num % den == 0
    return num // den


def sum_gl(n: int, q: int) -> int:
    """Exact sum of irreducible character degrees of GL(n, F_q)."""
    res = 1
    for i in range(1, n + 1):
        res *= (q ** i - (1 if i % 2 == 1 else 0))
    return res


def sum_u(n: int, q: int) -> int:
    """Exact sum of irreducible character degrees of U(n, F_{q^2})."""
    res = 1
    for i in range(1, n + 1):
        res *= (q ** i + (1 if i % 2 == 1 else 0))
    return res


def sum_gsp(n: int, q: int) -> int:
    """Exact sum of irreducible character degrees of GSp(2n, F_q), q odd."""
    p1 = 1
    p2 = 1
    for i in range(1, n + 1):
        p1 *= (q ** i + 1)
        p2 *= (q ** i + (-1 if i % 2 == 1 else 1))
    total = (p1 + p2) * (q - 1) * (q ** (n * (n + 1) // 2))
    assert total % 2 == 0
    return total // 2


def sum_even_e(n: int, q: int) -> int:
    """E_n(q) = sum_{k=0}^n q^{2k(n-k)} [n choose k]_{q^2}."""
    x = q * q
    total = 0
    for k in range(n + 1):
        total += (q ** (2 * k * (n - k))) * q_binom(n, k, x)
    return total


def sum_odd_o(n: int, q: int) -> int:
    """O_n(q) = sum_{k=0}^n q^{2k(n-k+1)} [n choose k]_{q^2} = S(SO(2n+1, F_q)) for odd q."""
    x = q * q
    total = 0
    for k in range(n + 1):
        total += (q ** (2 * k * (n - k + 1))) * q_binom(n, k, x)
    return total


def sum_orth_even(n: int, q: int, sign: int) -> int:
    """Exact S(O^sign(2n, F_q)) for odd q (Vinroot Thm 4.2(2)), sign in {+1, -1}."""
    e_n = sum_even_e(n, q)
    e_n1 = sum_even_e(n - 1, q)
    return e_n + (q ** (n - 1)) * (q ** n - sign) * e_n1


def go_lemma_rhs(n: int, q: int, sign: int) -> int:
    """Vinroot Lem 6.1 upper bound (q-1) * S(O^sign(2n, F_q)) for odd q."""
    return (q - 1) * sum_orth_even(n, q, sign)


def verify_qbinom_lemma() -> dict:
    """Verify [n choose k]_x * (x - 2) <= x^{k(n-k)} * (x - 1) for x = q^2."""
    checked = 0
    max_ratio = Fraction(0)
    worst = None
    for q in ALL_Q:
        x = q * q
        for n in range(0, N_MAX + 1):
            for k in range(0, n + 1):
                lhs = q_binom(n, k, x) * (x - 2)
                rhs = (x ** (k * (n - k))) * (x - 1)
                assert lhs <= rhs, (q, n, k, lhs, rhs)
                if k > 0 and k < n:
                    ratio = Fraction(q_binom(n, k, x), x ** (k * (n - k)))
                    if ratio > max_ratio:
                        max_ratio = ratio
                        worst = {"q": q, "n": n, "k": k, "ratio_num": ratio.numerator, "ratio_den": ratio.denominator}
                checked += 1
    return {"checked": checked, "worst_non_trivial": worst}


def verify_all_families() -> dict:
    """Verify exact conjectured, sharpened, and lower bounds across all families."""
    counts = {"GL": 0, "U": 0, "GSp": 0, "SO_odd_q": 0, "O_n_all_q": 0, "GO_plus_rhs": 0, "GO_minus_rhs": 0, "SO_4l": 0}
    sample_rows = []

    for n in range(1, N_MAX + 1):
        for q in ALL_Q:
            # GL(n, F_q): d = n^2, r = n
            s_gl = sum_gl(n, q)
            dr2_gl = n * (n - 1) // 2
            lb_gl = (q ** dr2_gl) * ((q - 1) ** n)
            ub_gl = (q ** dr2_gl) * ((q + 1) ** n)
            assert lb_gl <= s_gl < ub_gl, ("GL", n, q)
            assert s_gl < q ** (n * (n + 1) // 2), ("GL_tight", n, q)
            counts["GL"] += 1

            # U(n, F_{q^2}): d = n^2, r = n
            s_u = sum_u(n, q)
            assert lb_gl <= s_u <= ub_gl, ("U", n, q)
            if n == 1:
                assert s_u == ub_gl, ("U_eq", n, q)
            else:
                assert s_u < ub_gl, ("U_strict", n, q)
            counts["U"] += 1

            # Algebraic O_n(q) bound for all q >= 2
            s_on = sum_odd_o(n, q)
            ub_so = (q ** (n * n)) * ((q + 1) ** n)
            if n == 1:
                assert s_on == q * q + 1 < q * (q + 1), ("O1", q)
            else:
                sharp_so = (q ** (n * n + n - 2)) * ((q + 1) ** 2)
                assert s_on < sharp_so <= ub_so, ("On_sharp", n, q)
                c_so_num = q ** 6 + q ** 4 - q ** 2 + 1
                c_so_den = (q ** 2) * (q ** 2 - 2) * (q ** 2 + 1)
                assert s_on * c_so_den <= (q ** (n * n + n)) * c_so_num, ("On_cso", n, q)
                if q >= 3:
                    assert s_on < (q ** (n * n + n - 1)) * (q + 1), ("On_lin", n, q)
            counts["O_n_all_q"] += 1

            # Even sum E_n(q) analytic constant check
            s_en = sum_even_e(n, q)
            if n % 2 == 0:
                c_num = q ** 4 + 1
                c_den = (q ** 2 - 2) * (q ** 2 + 1)
                assert s_en * c_den <= (q ** (n * n)) * c_num, ("E_even", n, q)
            else:
                c_num = 2 * (q ** 8)
                c_den = (q ** 2 - 2) * (q ** 2 + 1) * (q ** 4 + 1)
                assert s_en * c_den <= (q ** (n * n - 1)) * c_num, ("E_odd", n, q)
                # Simplified upper bound 2*q^4 / ((q^2-2)*(q^2+1))
                assert s_en * (q ** 2 - 2) * (q ** 2 + 1) <= 2 * (q ** (n * n + 3)), ("E_odd_simp", n, q)

        for q in ODD_Q:
            # GSp(2n, F_q): d = 2n^2 + n + 1, r = n + 1, (d-r)/2 = n^2
            s_gsp = sum_gsp(n, q)
            lb_gsp = (q ** (n * n)) * ((q - 1) ** (n + 1))
            ub_gsp = (q ** (n * n)) * ((q + 1) ** (n + 1))
            assert lb_gsp <= s_gsp < ub_gsp, ("GSp", n, q)
            assert s_gsp <= (q ** (n * n)) * (q - 1) * ((q + 1) ** n), ("GSp_tight", n, q)
            counts["GSp"] += 1

            # SO(2n+1, F_q): d = 2n^2 + n, r = n, (d-r)/2 = n^2
            s_so = sum_odd_o(n, q)
            lb_so = (q ** (n * n)) * ((q - 1) ** n)
            ub_so = (q ** (n * n)) * ((q + 1) ** n)
            assert lb_so <= s_so < ub_so, ("SO", n, q)
            counts["SO_odd_q"] += 1

            # GO^{pm,o}(2n, F_q): d = 2n^2 - n + 1, r = n + 1, (d-r)/2 = n^2 - n
            ub_go = (q ** (n * n - n)) * ((q + 1) ** (n + 1))
            lb_go = (q ** (n * n - n)) * ((q - 1) ** (n + 1))
            for sgn, key in [(1, "GO_plus_rhs"), (-1, "GO_minus_rhs")]:
                rhs_go = go_lemma_rhs(n, q, sgn)
                assert rhs_go < ub_go, (key, n, q)
                if n >= 2:
                    sharp_go = (q ** (n * n - 1)) * ((q + 1) ** 2)
                    lin_go = (q ** (n * n)) * (q + 1)
                    assert rhs_go < lin_go < sharp_go <= ub_go, (key + "_sharp", n, q)
                    c_go_num = (q - 1) * (q + 1) * (q ** 3 + q ** 2 - q + 1)
                    c_go_den = (q ** 3) * (q ** 2 - 2)
                    assert rhs_go * c_go_den <= (q ** (n * n + 1)) * c_go_num, (key + "_cgo", n, q)
                else:
                    exact_go = (q - 1) ** 2 if sgn == 1 else q * q - 1
                    assert exact_go <= rhs_go < ub_go, (key + "_n1", q)
                    assert lb_go <= exact_go, (key + "_n1_lb", q)
                counts[key] += 1

            # Disconnected-center SO^{pm}(4l, F_q), n = 2l even: d = 2n^2 - n, r = n, (d-r)/2 = n^2 - n
            if n % 2 == 0:
                s_so4l = sum_even_e(n, q)
                ub_so4l = (q ** (n * n - n)) * ((q + 1) ** n)
                sharp_so4l = (q ** (n * n - 1)) * (q + 1)
                assert s_so4l < sharp_so4l < ub_so4l, ("SO4l", n, q)
                assert (q - 1) * s_so4l < q ** (n * n + 1) - q ** (n * n - 1), ("GO_4l", n, q)
                counts["SO_4l"] += 1

            if (n, q) in [(1, 3), (1, 5), (2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5)]:
                sample_rows.append({
                    "n": n,
                    "q": q,
                    "so_sum": s_so,
                    "so_sharp_ub": (q ** (n * n + n - 2)) * ((q + 1) ** 2) if n >= 2 else q * (q + 1),
                    "so_conj_ub": ub_so,
                    "go_plus_rhs": go_lemma_rhs(n, q, 1),
                    "go_minus_rhs": go_lemma_rhs(n, q, -1),
                    "go_sharp_ub": (q ** (n * n - 1)) * ((q + 1) ** 2) if n >= 2 else (q + 1) ** 2,
                    "go_conj_ub": ub_go,
                })

    return {"counts": counts, "sample_rows": sample_rows}


def count_involutions_mat_so3(q: int) -> tuple[int, int]:
    """Direct brute-force matrix enumeration of SO(3, F_q) for small prime q.
    Form is standard dot product x^2 + y^2 + z^2 = x^T x.
    Returns (order, involution_count) where involution means g^2 = I.
    """
    # Generate all vectors v in F_q^3 with v.v = 1
    unit_vecs = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a * a + b * b + c * c) % q == 1:
                    unit_vecs.append((a, b, c))
    order = 0
    inv = 0
    for u in unit_vecs:
        for v in unit_vecs:
            if (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % q != 0:
                continue
            # Unique w with u x v = w satisfies w.w = 1 and det(u,v,w) = 1
            w0 = (u[1] * v[2] - u[2] * v[1]) % q
            w1 = (u[2] * v[0] - u[0] * v[2]) % q
            w2 = (u[0] * v[1] - u[1] * v[0]) % q
            order += 1
            # Columns are u, v, w; matrix M has M[i][j] = col_j[i]
            # Check M^2 = I (for orthogonal M, M^2 = I iff M = M^T!)
            if u[1] == v[0] and u[2] == w0 and v[2] == w1:
                inv += 1
    return order, inv


def verify_small_groups_by_matrix_enum() -> list[dict]:
    """Verify exact Vinroot character degree sums against brute-force matrix enumeration."""
    checks = []
    for q in [3, 5, 7]:
        order, inv = count_involutions_mat_so3(q)
        expected_order = q * (q * q - 1)
        expected_inv = sum_odd_o(1, q)
        assert order == expected_order, (q, order, expected_order)
        assert inv == expected_inv, (q, inv, expected_inv)
        checks.append({"group": f"SO(3, F_{q})", "order": order, "involutions": inv, "formula": expected_inv})

    # Verify GO^{+,o}(2, F_q) and GO^{-,o}(2, F_q) directly as matrix groups over F_q
    for q in [3, 5, 7]:
        # Find a non-square delta mod q
        squares = {(a * a) % q for a in range(1, q)}
        delta = next(d for d in range(1, q) if d not in squares)

        # Split form J = [[0,1],[1,0]]: g^T J g = mu J and det(g) = mu
        go_plus = []
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    for d in range(q):
                        det = (a * d - b * c) % q
                        if det == 0:
                            continue
                        t00 = (2 * a * c) % q
                        t11 = (2 * b * d) % q
                        t01 = (a * d + b * c) % q
                        if t00 == 0 and t11 == 0 and t01 != 0 and det == t01:
                            go_plus.append((a, b, c, d))
        # Check abelian
        for g in go_plus:
            assert g[1] == 0 and g[2] == 0
        assert len(go_plus) == (q - 1) ** 2
        checks.append({"group": f"GO^{{+,o}}(2, F_{q})", "order": len(go_plus), "abelian": True, "degree_sum": (q - 1) ** 2})

        # Non-split form B = [[1,0],[0,-delta]]: g^T B g = mu B and det(g) = mu
        go_minus = []
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    for d in range(q):
                        det = (a * d - b * c) % q
                        if det == 0:
                            continue
                        t00 = (a * a - delta * c * c) % q
                        t11 = (b * b - delta * d * d) % q
                        t01 = (a * b - delta * c * d) % q
                        if t01 == 0 and t00 != 0 and t11 == (-delta * t00) % q and det == t00:
                            go_minus.append((a, b, c, d))
        for g in go_minus:
            assert g[0] == g[3] and g[1] == (delta * g[2]) % q
        assert len(go_minus) == q * q - 1
        checks.append({"group": f"GO^{{-,o}}(2, F_{q})", "order": len(go_minus), "abelian": True, "degree_sum": q * q - 1})

    # Verify O^+(2, F_q) and O^-(2, F_q) involution counts directly
    for q in [3, 5, 7]:
        squares = {(a * a) % q for a in range(1, q)}
        delta = next(d for d in range(1, q) if d not in squares)
        op_ord, op_inv = 0, 0
        om_ord, om_inv = 0, 0
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    for d in range(q):
                        if (2 * a * c) % q == 0 and (2 * b * d) % q == 0 and (a * d + b * c) % q == 1:
                            op_ord += 1
                            m00 = (a * a + b * c) % q
                            m01 = (a * b + b * d) % q
                            m10 = (c * a + d * c) % q
                            m11 = (c * b + d * d) % q
                            if m00 == 1 and m01 == 0 and m10 == 0 and m11 == 1:
                                op_inv += 1
                        if (a * a - delta * c * c) % q == 1 and (b * b - delta * d * d) % q == (-delta) % q and (a * b - delta * c * d) % q == 0:
                            om_ord += 1
                            m00 = (a * a + b * c) % q
                            m01 = (a * b + b * d) % q
                            m10 = (c * a + d * c) % q
                            m11 = (c * b + d * d) % q
                            if m00 == 1 and m01 == 0 and m10 == 0 and m11 == 1:
                                om_inv += 1
        assert op_ord == 2 * (q - 1) and op_inv == sum_orth_even(1, q, 1)
        assert om_ord == 2 * (q + 1) and om_inv == sum_orth_even(1, q, -1)
        checks.append({"group": f"O^+(2, F_{q})", "order": op_ord, "involutions": op_inv, "formula": sum_orth_even(1, q, 1)})
        checks.append({"group": f"O^-(2, F_{q})", "order": om_ord, "involutions": om_inv, "formula": sum_orth_even(1, q, -1)})

    return checks


def main() -> int:
    qb_res = verify_qbinom_lemma()
    fam_res = verify_all_families()
    mat_res = verify_small_groups_by_matrix_enum()

    # Exact polynomial positivity certificates in u = q - 2 and v = q - 3
    so_coeffs = [13, 92, 122, 70, 19, 2]
    even_coeffs = [22, 116, 144, 78, 20, 2]
    go_coeffs = [3, 25, 26, 9, 1]
    even_v_coeffs = [34, 72, 44, 11, 1]
    so_v_coeffs = [38, 154, 152, 65, 13, 1]
    go_n3_v_coeffs = [52, 404, 558, 335, 103, 16, 1]
    for q in range(2, 200):
        u = q - 2
        lhs_so = 2 * q ** 5 - q ** 4 - 2 * q ** 3 - 2 * q ** 2 - 4 * q - 3
        rhs_so = sum(c * (u ** i) for i, c in enumerate(so_coeffs))
        assert lhs_so == rhs_so and lhs_so > 0

        lhs_ev = 2 * (q ** 5 - q ** 3 - 2 * q ** 2 - 2 * q - 1)
        rhs_ev = sum(c * (u ** i) for i, c in enumerate(even_coeffs))
        assert lhs_ev == rhs_ev and lhs_ev > 0

        lhs_go = q ** 3 - 4 * q + 1
        assert lhs_go == q * (q * q - 4) + 1 and lhs_go > 0

        lhs_go_full = (q + 1) * lhs_go
        rhs_go_full = sum(c * (u ** i) for i, c in enumerate(go_coeffs))
        assert lhs_go_full == rhs_go_full and lhs_go_full > 0

        if q >= 3:
            v = q - 3
            lhs_ev_v = q ** 4 - q ** 3 - q ** 2 - 3 * q - 2
            rhs_ev_v = sum(c * (v ** i) for i, c in enumerate(even_v_coeffs))
            assert lhs_ev_v == rhs_ev_v and lhs_ev_v > 0

            lhs_so_v = q ** 5 - 2 * q ** 4 - q ** 3 - q ** 2 - 2 * q - 1
            rhs_so_v = sum(c * (v ** i) for i, c in enumerate(so_v_coeffs))
            assert lhs_so_v == rhs_so_v and lhs_so_v > 0

            lhs_go_v = q ** 6 - 2 * q ** 5 - 2 * q ** 4 - q ** 3 - q + 1
            rhs_go_v = sum(c * (v ** i) for i, c in enumerate(go_n3_v_coeffs))
            assert lhs_go_v == rhs_go_v and lhs_go_v > 0

    out = {
        "n_max": N_MAX,
        "all_q": ALL_Q,
        "odd_q": ODD_Q,
        "qbinom_lemma": qb_res,
        "families": fam_res["counts"],
        "sample_rows": fam_res["sample_rows"],
        "matrix_enumeration": mat_res,
        "poly_checks_u_range": [2, 199],
        "poly_checks_v_range": [3, 199],
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_summary.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(out, fh, indent=2)
        fh.write("\n")

    print("verify_zero_float: PASS")
    print(f"  q-binom checks: {qb_res['checked']}")
    print(f"  family checks:  {fam_res['counts']}")
    print(f"  matrix enums:   {len(mat_res)} groups exact")
    print(f"  wrote {out_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
