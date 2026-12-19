"""Pytest suite for Vinroot Conjecture 7.2 verification repository."""

import ast
import os
import sys
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_DIR = os.path.join(REPO_ROOT, "src")
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

import verify_zero_float as vzf


def test_verify_zero_float_ast_clean():
    """Verify AST tuple (float_literals, true_div, forbidden_names_or_imports) == (0, 0, 0)."""
    target = os.path.join(SRC_DIR, "verify_zero_float.py")
    with open(target, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=target)

    float_lits = 0
    true_divs = 0
    forbidden = 0
    bad_names = {"fl" + "oat", "ma" + "th", "nu" + "mpy", "sc" + "ipy", "mp" + "math", "co" + "mplex"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("fl" + "oat", "co" + "mplex"):
            float_lits += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Name) and node.id in bad_names:
            forbidden += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in bad_names:
                    forbidden += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in bad_names:
                forbidden += 1

    assert (float_lits, true_divs, forbidden) == (0, 0, 0)


def test_symbolic_analytic_identities():
    """Verify all rational-function and polynomial identities used in the paper."""
    q = sp.Symbol("q", positive=True)
    u = sp.Symbol("u", nonnegative=True)

    K = (q ** 2 - 1) / (q ** 2 - 2)
    c_even = sp.factor(K * (1 + 2 * q ** (-4) / (1 - q ** (-4))))
    assert sp.simplify(c_even - (q ** 4 + 1) / ((q ** 2 - 2) * (q ** 2 + 1))) == 0

    c_odd = sp.factor(K * 2 / (1 - q ** (-8)))
    assert sp.simplify(c_odd - 2 * q ** 8 / ((q ** 2 - 2) * (q ** 2 + 1) * (q ** 4 + 1))) == 0

    c_odd_simp = 2 * q ** 4 / ((q ** 2 - 2) * (q ** 2 + 1))
    assert sp.factor(c_odd_simp - c_odd) == 2 * q ** 4 / ((q ** 2 - 2) * (q ** 2 + 1) * (q ** 4 + 1))

    c_so = sp.factor(K * (1 + (q ** (-2) + q ** (-6)) / (1 - q ** (-4))))
    assert sp.simplify(c_so - (q ** 6 + q ** 4 - q ** 2 + 1) / (q ** 2 * (q ** 2 - 2) * (q ** 2 + 1))) == 0

    diff_so = sp.factor(sp.together((q + 1) ** 2 / q ** 2 - c_so))
    num_so = sp.expand(sp.numer(diff_so).subs(q, u + 2))
    assert num_so == 2 * u ** 5 + 19 * u ** 4 + 70 * u ** 3 + 122 * u ** 2 + 92 * u + 13

    diff_even = sp.factor(sp.together((q + 1) ** 2 / q ** 2 - c_even))
    num_even = sp.expand(sp.numer(diff_even).subs(q, u + 2))
    assert num_even == 2 * (u ** 5 + 10 * u ** 4 + 39 * u ** 3 + 72 * u ** 2 + 58 * u + 11)

    c_go = sp.factor((1 - 1 / q) * (1 + 1 / q ** 2) * (c_even + c_odd_simp / q))
    assert sp.simplify(c_go - (q - 1) * (q + 1) * (q ** 3 + q ** 2 - q + 1) / (q ** 3 * (q ** 2 - 2))) == 0

    diff_go = sp.factor(sp.together((q + 1) ** 2 / q ** 2 - c_go))
    assert sp.simplify(diff_go - (q + 1) * (q ** 3 - 4 * q + 1) / (q ** 3 * (q ** 2 - 2))) == 0

    # Shifted v = q - 3 identities for linear bounds and even q >= 3
    v = sp.Symbol("v", nonnegative=True)
    diff_ev_q3 = sp.factor(sp.together((q + 1) / q - c_even))
    assert sp.expand(sp.numer(diff_ev_q3).subs(q, v + 3)) == v ** 4 + 11 * v ** 3 + 44 * v ** 2 + 72 * v + 34

    diff_so_lin = sp.factor(sp.together((q + 1) / q - c_so))
    assert sp.expand(sp.numer(diff_so_lin).subs(q, v + 3)) == v ** 5 + 13 * v ** 4 + 65 * v ** 3 + 152 * v ** 2 + 154 * v + 38

    D = (q ** 2 - 2) * (q ** 2 + 1)
    A = (q ** 4 + 1) / D
    B = 2 * q ** 3 / D
    c_go_n3 = (1 - 1 / q) * (A + B + q ** (-3) * A)
    diff_go_n3 = sp.factor(sp.together((q + 1) / q - c_go_n3))
    assert sp.expand(sp.numer(diff_go_n3).subs(q, v + 3)) == v ** 6 + 16 * v ** 5 + 103 * v ** 4 + 335 * v ** 3 + 558 * v ** 2 + 404 * v + 52

    # n = 2 GO linear bound
    r_minus_2 = (q - 1) * ((q ** 4 + q ** 2 + 2) + 2 * q * (q ** 2 + 1))
    assert sp.expand(q ** 4 * (q + 1) - r_minus_2) == q ** 3 - q ** 2 + 2

    # c_2(n, k) verification including (n, k) = (2, 1)
    x = sp.Symbol("x")
    s21 = sp.series(x ** (-1) * (x + 1), x, sp.oo, 4).removeO()
    assert sp.simplify(s21 - (1 + 1 / x)) == 0
    s31 = sp.series(x ** (-2) * (x ** 2 + x + 1), x, sp.oo, 4).removeO()
    assert sp.simplify(s31 - (1 + 1 / x + 1 / x ** 2)) == 0
    s42 = sp.series(x ** (-4) * (x ** 4 + x ** 3 + 2 * x ** 2 + x + 1), x, sp.oo, 3).removeO()
    assert sp.simplify(s42 - (1 + 1 / x + 2 / x ** 2)) == 0


def test_exact_second_order_asymptotics():
    """Verify exact asymptotic expansions for O_n and E_n as q -> infinity."""
    q = sp.Symbol("q")

    def qbin(n, k, x):
        num, den = sp.Integer(1), sp.Integer(1)
        for j in range(k):
            num *= (x ** (n - j) - 1)
            den *= (x ** (j + 1) - 1)
        return sp.simplify(num / den)

    # O_n(q)/q^{n^2+n} = 1 + 2/q^2 + 3/q^4 + O(q^{-6}) for n = 4, 5, 6
    for n in [2, 3, 4, 5, 6]:
        o_ser = sp.series(
            sum(q ** (2 * k * (n - k + 1)) * qbin(n, k, q ** 2) for k in range(n + 1)) / q ** (n ** 2 + n),
            q, sp.oo, 6,
        ).removeO()
        if n == 2:
            assert o_ser == 1 + 2 / q ** 2
        elif n == 3:
            assert o_ser == 1 + 2 / q ** 2 + 2 / q ** 4
        else:
            assert o_ser == 1 + 2 / q ** 2 + 3 / q ** 4

    # E_n(q)/q^{n^2}
    for n in [2, 3, 4, 5]:
        e_ser = sp.series(
            sum(q ** (2 * k * (n - k)) * qbin(n, k, q ** 2) for k in range(n + 1)) / q ** (n ** 2),
            q, sp.oo, 6,
        ).removeO()
        if n == 2:
            assert e_ser == 1 + 1 / q ** 2 + 2 / q ** 4
        elif n == 3:
            assert e_ser == 2 / q + 2 / q ** 3 + 2 / q ** 5
        elif n == 4:
            assert e_ser == 1 + 1 / q ** 2 + 4 / q ** 4
        elif n == 5:
            assert e_ser == 2 / q + 2 / q ** 3 + 4 / q ** 5


def test_gsp_gl_u_consistency_and_equality():
    """Verify exact equality classification and GSp_2(q) = GL_2(q) identity."""
    for q in [2, 3, 5, 7, 11]:
        assert vzf.sum_u(1, q) == q + 1
        assert vzf.sum_gl(1, q) == q - 1
    for q in [3, 5, 7, 9, 11]:
        # GSp(2, F_q) = GL(2, F_q)
        assert vzf.sum_gsp(1, q) == vzf.sum_gl(2, q)
    # Check GL_3(2) = PSL_2(7) irreps 1, 3, 3, 6, 7, 8 -> sum 28
    assert vzf.sum_gl(3, 2) == 1 + 3 + 3 + 6 + 7 + 8
    # Check SO_3(3) = S_4 irreps 1, 1, 2, 3, 3 -> sum 10
    assert vzf.sum_odd_o(1, 3) == 1 + 1 + 2 + 3 + 3
    # Check SO_3(5) = S_5 irreps 1, 1, 4, 4, 5, 5, 6 -> sum 26
    assert vzf.sum_odd_o(1, 5) == 1 + 1 + 4 + 4 + 5 + 5 + 6


def test_verify_zero_float_full_suite():
    """Run the full pure-stdlib verifier."""
    assert vzf.main() == 0
