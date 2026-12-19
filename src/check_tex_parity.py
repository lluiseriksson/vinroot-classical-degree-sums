"""Parity checker: parses real LaTeX table cells in paper/main.tex against
src/results_summary.json and Lean declarations in lean/VinrootClassical.lean.
"""

import json
import os
import re
import sys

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
    # Check author has no accent/tilde
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    # Check no forbidden dashes in non-comment lines (outside LaTeX page ranges in bibliography? No, forbid --, —, – everywhere in prose!)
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
    n_lean = check_lean_table(tex, lean_src, audit_src)
    check_typography(tex)
    print(f"check_tex_parity: PASS (sample_rows={n_rows}, lean_decls={n_lean})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
