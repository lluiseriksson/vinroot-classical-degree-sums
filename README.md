# Uniform Rank-Independent Upper Bounds and Even-Characteristic Extensions for Vinroot's Character Degree Sum Conjecture

Author: **Lluis Eriksson**  
License: MIT

This repository accompanies the paper refining and extending C. R. Vinroot's Conjecture 7.1 (J. Algebra Appl. 9 (2010), no. 4, 633-658, arXiv:0908.2398v1, DOI: 10.1142/S0219498810004166), previously resolved in odd characteristic by F. Jiang and C. R. Vinroot (Finite Fields Appl. 17 (2011), 532-551, DOI: 10.1016/j.ffa.2011.03.002) with rank-dependent factors $(1 + q^{-2})^n$.

Our main theorem proves rank-independent uniform upper bounds across all five connected classical families with connected center in **both odd and even characteristic**:

- $\mathrm{GL}(n, \mathbb{F}_q)$ and $\mathrm{U}(n, \mathbb{F}_{q^2})$ for all $n \ge 1$ and all prime powers $q \ge 2$ (upper-bound equality iff $\mathrm{U}(1, \mathbb{F}_{q^2})$),
- $\mathrm{GSp}(2n, \mathbb{F}_q)$ for all $n \ge 1$ and all prime powers $q \ge 2$,
- $\mathrm{SO}(2n+1, \mathbb{F}_q)$ ($q$ odd) and $\mathrm{Sp}(2n, \mathbb{F}_q)$ ($q$ even): $S(G) \le q^{n^2+n} C_{\mathrm{SO}}(q) < q^{n^2+n-1}(q+1)$ for all $n \ge 1, q \ge 3$ (and $< q^{n^2+n-2}(q+1)^2$ for $n \ge 2, q \ge 2$),
- $\mathrm{GO}^{\pm,\circ}(2n, \mathbb{F}_q)$ for all $n \ge 2$ and all prime powers $q$: $< q^{n^2}(q+1)$ for $q \ge 3$ (and $< q^{n^2-1}(q+1)^2$ for $q \ge 2$; $< q^{4l^2+1}(1 - q^{-2})$ for $n = 2l$ and odd $q \ge 3$).

Also included are the disconnected-center corollary for $\mathrm{SO}^{\pm}(4l, \mathbb{F}_q)$ ($l \ge 1$, odd $q \ge 3$) and fixed-$n$ second-order asymptotics as $q \to \infty$.

## Verification Layers

1. **Exact zero-float verifier:** `python src/verify_zero_float.py` (pure stdlib `int`/`Fraction`, AST audit `(0, 0, 0)`).
2. **50-dps numerical cross-check (not a proof):** `python src/hp_check.py`.
3. **Unit & symbolic test suite:** `pytest -W error -v`.
4. **TeX/SymPy/Lean parity checker:** `python src/check_tex_parity.py` (parses `tab:samples`, all 5 shifted polynomials in Lemma 3.3 verbatim, and all 35 Lean declarations in `tab:lean`).
5. **Pure-`Init` Lean 4.36.0 formalization (35 audited theorems, zero Mathlib, zero `sorry`, zero `native_decide`, `warningAsError := true`):**
   ```bash
   cd lean && lake build VinrootClassical && lake env lean AuditAxioms.lean && lake env leanchecker --fresh VinrootClassical
   ```
6. **Integrity manifest:** `sha256sum -c SHA256SUMS` (LF line endings enforced by `.gitattributes`).
