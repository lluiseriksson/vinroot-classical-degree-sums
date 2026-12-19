# Vinroot's Character Degree Sum Upper Bound for Connected Classical Groups with Connected Center

Author: **Lluis Eriksson**  
License: MIT

This repository accompanies the paper proving C. R. Vinroot's conjectured upper bound (J. Algebra Appl. 9 (2010), no. 4, 633-658, arXiv:0908.2398v1, Section 7, Conjecture 7.2):

$$\sum_{\chi \in \operatorname{Irr}(\mathbf{G}(\mathbb{F}_q))} \chi(1) \le q^{(d-r)/2}(q+1)^r$$

unconditionally for all five families of connected classical groups with connected center treated in Vinroot's Theorem 6.2:

- $\mathrm{GL}(n, \mathbb{F}_q)$ for all $n \ge 1$ and all prime powers $q \ge 2$ (strict),
- $\mathrm{U}(n, \mathbb{F}_{q^2})$ for all $n \ge 1$ and all prime powers $q \ge 2$ (equality iff $n = 1$),
- $\mathrm{GSp}(2n, \mathbb{F}_q)$ for all $n \ge 1$ and all odd prime powers $q \ge 3$ (strict),
- $\mathrm{SO}(2n+1, \mathbb{F}_q)$ for all $n \ge 1$ and all odd prime powers $q \ge 3$ (strict; sharpened to $q^{n^2+n-2}(q+1)^2$ for $n \ge 2$),
- $\mathrm{GO}^{\pm,\circ}(2n, \mathbb{F}_q)$ for all $n \ge 1$ and all odd prime powers $q \ge 3$ (strict; sharpened to $q^{n^2-1}(q+1)^2$ for $n \ge 2$).

Also included are the disconnected-center corollary for $\mathrm{SO}^{\pm}(4l, \mathbb{F}_q)$ ($l \ge 1$, odd $q \ge 3$) and exact second-order asymptotics as $q \to \infty$ for fixed $n$. Even-$q$ symplectic/orthogonal groups and exceptional reductive groups remain open.

## Verification Layers

1. **Exact zero-float verifier:** `python src/verify_zero_float.py` (pure stdlib `int`/`Fraction`, AST audit `(0, 0, 0)`).
2. **50-dps numerical cross-check (not a proof):** `python src/hp_check.py`.
3. **Unit & symbolic test suite:** `pytest -W error -v`.
4. **TeX/Lean parity checker:** `python src/check_tex_parity.py`.
5. **Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`):**
   ```bash
   cd lean && lake build VinrootClassical && lake env lean AuditAxioms.lean && leanchecker --fresh VinrootClassical
   ```
6. **Integrity manifest:** `sha256sum -c SHA256SUMS` (LF line endings enforced by `.gitattributes`).
