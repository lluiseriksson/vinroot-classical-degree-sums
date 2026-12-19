"""Parity checker: parses real LaTeX table cells, shifted polynomial certificates,
and Lean declarations in paper/main.tex against src/results_summary.json, SymPy,
and lean/AuditAxioms.lean.
"""

import json
import os
import re
import sys
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def clean_num(cell: str) -> int:
    s = cell.strip().replace("$", "").replace(",", "").replace(" ", "")
    s = re.sub(r"\\textbf\{([^}]*)\}", r"\1", s)
    return int(s)


def check_sample_table(tex: str, results: dict) -> int:
    m = re.search(r"\\label\{tab:samples\}.*?\\begin\{tabular\}.*?\n(.*?)\\end\{tabular\}", tex, re.S)
    assert m, "Could not find table tab:samples in paper/main.tex"
    body = m.group(1)

    parsed = {}
    for line in body.splitlines():
        line = line.strip()
        if "&" not in line or line.startswith("\\hline") or line.startswith("\\toprule") or line.startswith("\\midrule") or line.startswith("\\bottomrule"):
            continue
        if line.startswith("$n$") or line.startswith("Family"):
            continue
        parts = [p.strip() for p in line.split("\\\\")[0].split("&")]
        if len(parts) != 8:
            continue
        n = clean_num(parts[0])
        q = clean_num(parts[1])
        parsed[(n, q)] = {
            "so_sum": clean_num(parts[2]),
            "so_sharp_ub": clean_num(parts[3]),
            "so_conj_ub": clean_num(parts[4]),
            "go_plus_rhs": clean_num(parts[5]),
            "go_minus_rhs": clean_num(parts[6]),
            "go_conj_ub": clean_num(parts[7]),
        }

    expected = {(r["n"], r["q"]): r for r in results["sample_rows"]}
    assert set(parsed.keys()) == set(expected.keys()), (set(parsed.keys()), set(expected.keys()))
    for key, exp in expected.items():
        got = parsed[key]
        for field, val in got.items():
            assert val == exp[field], f"Mismatch at {key}.{field}: tex={val} vs json={exp[field]}"
    return len(parsed)


def parse_tex_poly(expr: str, var_name: str):
    """Parse a simple polynomial in LaTeX (e.g. 'v^4 + 11v^3 + 44v^2 + 72v + 34')."""
    s = expr.replace(" ", "").replace("{", "").replace("}", "")
    s = re.sub(r"(\d)(" + var_name + r")", r"\1*\2", s)
    s = s.replace("^", "**")
    sym = sp.Symbol(var_name)
    return sp.sympify(s, locals={var_name: sym})


def check_shifted_polys(tex: str) -> int:
    """Parse and verify every shifted polynomial certificate in Lemma 3.3."""
    q, u, v = sp.symbols("q u v")
    checks = [
        ("2u^5 + 19u^4 + 70u^3 + 122u^2 + 92u + 13", (2 * q ** 5 - q ** 4 - 2 * q ** 3 - 2 * q ** 2 - 4 * q - 3).subs(q, u + 2), "u"),
        ("u^5 + 10u^4 + 39u^3 + 72u^2 + 58u + 11", (q ** 5 - q ** 3 - 2 * q ** 2 - 2 * q - 1).subs(q, u + 2), "u"),
        ("v^4 + 11v^3 + 44v^2 + 72v + 34", (q ** 4 - q ** 3 - q ** 2 - 3 * q - 2).subs(q, v + 3), "v"),
        ("v^5 + 13v^4 + 65v^3 + 152v^2 + 154v + 38", (q ** 5 - 2 * q ** 4 - q ** 3 - q ** 2 - 2 * q - 1).subs(q, v + 3), "v"),
        ("v^6 + 16v^5 + 103v^4 + 335v^3 + 558v^2 + 404v + 52", (q ** 6 - 2 * q ** 5 - 2 * q ** 4 - q ** 3 - q + 1).subs(q, v + 3), "v"),
    ]
    for poly_str, expected, var_name in checks:
        assert poly_str in tex, f"Expected polynomial {poly_str!r} not found verbatim in paper/main.tex"
        parsed = parse_tex_poly(poly_str, var_name)
        assert sp.expand(parsed - expected) == 0, f"Polynomial mismatch for {poly_str}: {sp.expand(parsed - expected)}"
    # Also forbid the old wrong v^4 expansion
    assert "42v^2" not in tex and "60v" not in tex
    return len(checks)


def check_lean_table(tex: str, lean_src: str, audit_src: str) -> int:
    m = re.search(r"\\label\{tab:lean\}.*?\\begin\{tabular\}.*?\n(.*?)\\end\{tabular\}", tex, re.S)
    assert m, "Could not find table tab:lean in paper/main.tex"
    body = m.group(1)

    lean_decls = set(re.findall(r"^(?:theorem|lemma|def)\s+([A-Za-z0-9_']+)", lean_src, re.M))
    audited = set(re.findall(r"^#print axioms\s+VinrootClassical\.([A-Za-z0-9_']+)", audit_src, re.M))

    table_decls = []
    for line in body.splitlines():
        line = line.strip()
        if "&" not in line:
            continue
        tm = re.match(r"\\texttt\{([^}]+)\}", line)
        if tm:
            name = tm.group(1).replace("\\_", "_")
            table_decls.append(name)

    assert len(table_decls) == len(set(table_decls)), "Duplicate entries in tab:lean"
    assert len(table_decls) > 0, "No entries parsed from tab:lean"
    missing_lean = set(table_decls) - lean_decls
    missing_audit = set(table_decls) - audited
    extra_audit = audited - set(table_decls)
    assert not missing_lean, f"Table decls missing in Lean: {missing_lean}"
    assert not missing_audit, f"Table decls missing in AuditAxioms: {missing_audit}"
    assert not extra_audit, f"Audited decls missing in tab:lean: {extra_audit}"
    return len(table_decls)


def check_typography(tex: str) -> None:
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    body_end = tex.find("\\begin{thebibliography}")
    body = tex[:body_end] if body_end != -1 else tex
    for lineno, line in enumerate(body.splitlines(), 1):
        code = line.split("%", 1)[0]
        for bad in ("--", "\u2014", "\u2013"):
            assert bad not in code, f"Forbidden dash {bad!r} at line {lineno}: {code}"


def main() -> int:
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    res_path = os.path.join(REPO_ROOT, "src", "results_summary.json")
    lean_path = os.path.join(REPO_ROOT, "lean", "VinrootClassical.lean")
    audit_path = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")

    with open(tex_path, "r", encoding="utf-8") as fh:
        tex = fh.read()
    with open(res_path, "r", encoding="utf-8") as fh:
        results = json.load(fh)
    with open(lean_path, "r", encoding="utf-8") as fh:
        lean_src = fh.read()
    with open(audit_path, "r", encoding="utf-8") as fh:
        audit_src = fh.read()

    n_rows = check_sample_table(tex, results)
    n_polys = check_shifted_polys(tex)
    n_lean = check_lean_table(tex, lean_src, audit_src)
    check_typography(tex)
    print(f"check_tex_parity: PASS (sample_rows={n_rows}, shifted_polys={n_polys}, lean_decls={n_lean})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
