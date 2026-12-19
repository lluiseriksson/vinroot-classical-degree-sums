/-
Pure-Init Lean 4.36.0 formalization of the unconditional algebraic core
for Vinroot (2010, arXiv:0908.2398v1), Conjecture 7.2, on connected
classical groups with connected center.

Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
Every main theorem is proved unconditionally for all natural numbers
in the stated domain (not only finite spot checks).
-/

namespace VinrootClassical

/-- Finite sum `∑_{i=0}^{m-1} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

theorem sumRange_congr {f g : Nat → Nat} {m : Nat}
    (h : ∀ i, i < m → f i = g i) : sumRange f m = sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_le {f g : Nat → Nat} {m : Nat}
    (h : ∀ i, i < m → f i ≤ g i) : sumRange f m ≤ sumRange g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h m (Nat.lt_succ_self m))

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (m : Nat) :
    c * sumRange f m = sumRange (fun i => c * f i) m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_add (f g : Nat → Nat) (m : Nat) :
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_succ_front (f : Nat → Nat) (m : Nat) :
    sumRange f (m + 1) = f 0 + sumRange (fun i => f (i + 1)) m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    calc sumRange f (m + 2)
        = sumRange f (m + 1) + f (m + 1) := rfl
      _ = (f 0 + sumRange (fun i => f (i + 1)) m) + f (m + 1) := by rw [ih]
      _ = f 0 + (sumRange (fun i => f (i + 1)) m + f (m + 1)) := Nat.add_assoc _ _ _
      _ = f 0 + sumRange (fun i => f (i + 1)) (m + 1) := rfl

theorem sumRange_rev (f : Nat → Nat) (m : Nat) :
    sumRange f m = sumRange (fun i => f (m - 1 - i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ_front (fun i => f (m + 1 - 1 - i)) m]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hrest : sumRange (fun i => f (m + 1 - 1 - (i + 1))) m =
        sumRange (fun i => f (m - 1 - i)) m :=
      sumRange_congr (fun i _ => by congr 1; omega)
    rw [hrest, ← ih, sumRange, Nat.add_comm]

theorem sumRange_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, sumRange, ih, sumRange, Nat.add_assoc]

/-- Triangular number `k * (k + 1) / 2`. -/
def tri (k : Nat) : Nat := k * (k + 1) / 2

theorem tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    have h1 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
    rw [h1, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
  rw [h]
  omega

theorem tri_add_prev (n : Nat) (hn : 1 ≤ n) : tri n + n * (n - 1) / 2 = n * n := by
  unfold tri
  cases n with
  | zero => omega
  | succ m =>
    have hmod : ∀ j, (j * (j + 1)) % 2 = 0 := by
      intro j
      induction j with
      | zero => simp
      | succ t ih =>
        have h : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (t + 1) t, Nat.mul_comm (t + 1) 2]
        rw [h]
        omega
    have hm1 := hmod (m + 1)
    have hm2 := hmod m
    have heq : (m + 1) * (m + 2) + (m + 1) * m = 2 * ((m + 1) * (m + 1)) := by
      rw [← Nat.mul_add]
      have : m + 2 + m = 2 * (m + 1) := by omega
      rw [this]
      ac_rfl
    have hcomm : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
    simp only [Nat.add_sub_cancel]
    have hd1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm1)
    have hd2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm2)
    have hgoal_eq : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := rfl
    rw [hgoal_eq]
    omega

theorem tri_sub_n (n : Nat) (hn : 1 ≤ n) : tri n = n * (n - 1) / 2 + n := by
  unfold tri
  cases n with
  | zero => omega
  | succ m =>
    have h : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (m + 1) 2]
    simp only [Nat.add_sub_cancel]
    rw [h]
    omega

theorem half_prod_succ (m : Nat) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ k =>
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have : (k + 2) * (k + 1) = (k + 1) * (k + 2) := Nat.mul_comm _ _
      rw [this, Nat.mul_add, Nat.mul_comm (k + 1) 2]
    simp only [Nat.add_sub_cancel]
    rw [h]
    omega

/-- Small helper: `(a - 1) * c + c = a * c` when `1 ≤ a`. -/
theorem sub_one_mul_add {a : Nat} (ha : 1 ≤ a) (c : Nat) : (a - 1) * c + c = a * c := by
  calc (a - 1) * c + c = (a - 1) * c + 1 * c := by rw [Nat.one_mul]
    _ = ((a - 1) + 1) * c := (Nat.add_mul (a - 1) 1 c).symm
    _ = a * c := by rw [Nat.sub_add_cancel ha]

/-- Product `∏_{j=1}^{k} (x^(start + j - 1) - 1)`. -/
def prodPowSubOne (x start k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => prodPowSubOne x start k' * (x ^ (start + k') - 1)

/-- Product `∏_{j=1}^{k} x^(start + j - 1)`. -/
def prodPow (x start k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => prodPow x start k' * x ^ (start + k')

theorem prodPow_one_eq (x k : Nat) : prodPow x 1 k = x ^ tri k := by
  induction k with
  | zero => simp [prodPow, tri]
  | succ k ih =>
    simp only [prodPow, ih, ← Nat.pow_add, tri_succ]
    congr 1
    omega

theorem prodPow_shift_eq (x s k : Nat) :
    prodPow x (s + 1) k = x ^ (k * s) * prodPow x 1 k := by
  induction k with
  | zero => simp [prodPow]
  | succ k ih =>
    simp only [prodPow, ih]
    have h1 : x ^ (s + 1 + k) = x ^ s * x ^ (1 + k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : x ^ ((k + 1) * s) = x ^ (k * s) * x ^ s := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.succ_mul]
    rw [h1, h2]
    ac_rfl

theorem prodPowSubOne_le_prodPow (x start k : Nat) :
    prodPowSubOne x start k ≤ prodPow x start k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [prodPowSubOne, prodPow]
    exact Nat.mul_le_mul ih (Nat.sub_le _ 1)

theorem prodPowSubOne_pos {x start k : Nat} (hx : 2 ≤ x) (hs : 1 ≤ start) :
    0 < prodPowSubOne x start k := by
  induction k with
  | zero => simp [prodPowSubOne]
  | succ k ih =>
    simp only [prodPowSubOne]
    have hp : 2 ≤ x ^ (start + k) := by
      calc 2 ≤ x := hx
        _ = x ^ 1 := (Nat.pow_one x).symm
        _ ≤ x ^ (start + k) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos ih (by omega)

/-- Cleared-denominator sum `S_k(x) = ∑_{j=1}^k x^(tri k - j)`. -/
def geomDrop (x k : Nat) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 => geomDrop x k' * x ^ (k' + 1) + x ^ tri k'

/-- Cleared-denominator Weierstrass bound: `P_k(x) + S_k(x) ≥ x^(tri k)`. -/
theorem weierstrass_cleared {x : Nat} (hx : 1 ≤ x) (k : Nat) :
    x ^ tri k ≤ prodPowSubOne x 1 k + geomDrop x k := by
  induction k with
  | zero => simp [prodPowSubOne, geomDrop, tri]
  | succ k ih =>
    have hPk_le : prodPowSubOne x 1 k ≤ x ^ tri k := by
      rw [← prodPow_one_eq]
      exact prodPowSubOne_le_prodPow x 1 k
    have hpow_pos : 1 ≤ x ^ (1 + k) := Nat.one_le_pow (1 + k) x hx
    have hadd_back : prodPowSubOne x 1 k * (x ^ (1 + k) - 1) + prodPowSubOne x 1 k =
        prodPowSubOne x 1 k * x ^ (1 + k) := by
      calc prodPowSubOne x 1 k * (x ^ (1 + k) - 1) + prodPowSubOne x 1 k
          = prodPowSubOne x 1 k * (x ^ (1 + k) - 1 + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = prodPowSubOne x 1 k * x ^ (1 + k) := by
              rw [Nat.sub_add_cancel hpow_pos]
    have hcomm_exp : x ^ (k + 1) = x ^ (1 + k) := by congr 1; omega
    have hstep : (prodPowSubOne x 1 k + geomDrop x k) * x ^ (1 + k) ≤
        prodPowSubOne x 1 (k + 1) + geomDrop x (k + 1) := by
      simp only [prodPowSubOne, geomDrop, hcomm_exp, Nat.add_mul]
      omega
    calc x ^ tri (k + 1)
        = x ^ tri k * x ^ (1 + k) := by
            rw [tri_succ, Nat.pow_add, hcomm_exp]
      _ ≤ (prodPowSubOne x 1 k + geomDrop x k) * x ^ (1 + k) :=
            Nat.mul_le_mul_right _ ih
      _ ≤ prodPowSubOne x 1 (k + 1) + geomDrop x (k + 1) := hstep

/-- Exact geometric bound with tail term:
`(x - 1) * geomDrop x k + x ^ (tri k - k) ≤ x ^ tri k`. -/
theorem geomDrop_tight {x : Nat} (hx : 1 ≤ x) (k : Nat) :
    (x - 1) * geomDrop x k + x ^ (tri k - k) ≤ x ^ tri k := by
  induction k with
  | zero => simp [geomDrop, tri]
  | succ k ih =>
    have hts : tri (k + 1) - (k + 1) = tri k := by rw [tri_succ]; omega
    have hadd : (x - 1) * x ^ tri k + x ^ tri k = x * x ^ tri k :=
      sub_one_mul_add hx (x ^ tri k)
    have hpow_le : x ≤ x ^ (k + 1) := by
      calc x = x ^ 1 := (Nat.pow_one x).symm
        _ ≤ x ^ (k + 1) := Nat.pow_le_pow_right hx (by omega)
    have hk_le : k ≤ tri k := by
      clear ih hts hadd hpow_le
      induction k with
      | zero => simp [tri]
      | succ j _ => rw [tri_succ]; omega
    have hx_le : x * x ^ tri k ≤ x ^ (tri k - k) * x ^ (k + 1) := by
      have heq_exp : tri k = (tri k - k) + k := by omega
      calc x * x ^ tri k
          = x * (x ^ (tri k - k) * x ^ k) := by rw [← Nat.pow_add, ← heq_exp]
        _ = x ^ (tri k - k) * (x ^ k * x) := by ac_rfl
        _ ≤ x ^ (tri k - k) * x ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.le_refl _
    have hstep_le : ((x - 1) * geomDrop x k) * x ^ (k + 1) + x * x ^ tri k ≤
        x ^ tri k * x ^ (k + 1) := by
      calc ((x - 1) * geomDrop x k) * x ^ (k + 1) + x * x ^ tri k
          ≤ ((x - 1) * geomDrop x k) * x ^ (k + 1) + x ^ (tri k - k) * x ^ (k + 1) :=
              Nat.add_le_add_left hx_le _
        _ = ((x - 1) * geomDrop x k + x ^ (tri k - k)) * x ^ (k + 1) := by
              rw [Nat.add_mul]
        _ ≤ x ^ tri k * x ^ (k + 1) := Nat.mul_le_mul_right _ ih
    calc (x - 1) * geomDrop x (k + 1) + x ^ (tri (k + 1) - (k + 1))
        = (x - 1) * (geomDrop x k * x ^ (k + 1) + x ^ tri k) + x ^ tri k := by
            rw [geomDrop, hts]
      _ = ((x - 1) * geomDrop x k) * x ^ (k + 1) + ((x - 1) * x ^ tri k + x ^ tri k) := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = ((x - 1) * geomDrop x k) * x ^ (k + 1) + x * x ^ tri k := by rw [hadd]
      _ ≤ x ^ tri k * x ^ (k + 1) := hstep_le
      _ = x ^ (tri k + (k + 1)) := by rw [← Nat.pow_add]
      _ = x ^ tri (k + 1) := by rw [tri_succ]

/-- Cleared-denominator q-binomial denominator lower bound:
`(x - 2) * x ^ tri k ≤ (x - 1) * prodPowSubOne x 1 k` for all `x ≥ 2`, `k ≥ 0`. -/
theorem denom_lower_bound {x : Nat} (hx : 2 ≤ x) (k : Nat) :
    (x - 2) * x ^ tri k ≤ (x - 1) * prodPowSubOne x 1 k := by
  have hw := Nat.mul_le_mul_left (x - 1) (weierstrass_cleared (by omega : 1 ≤ x) k)
  rw [Nat.mul_add] at hw
  have hg := geomDrop_tight (by omega : 1 ≤ x) k
  have hx12 : (x - 2) * x ^ tri k + x ^ tri k = (x - 1) * x ^ tri k := by
    calc (x - 2) * x ^ tri k + x ^ tri k
        = (x - 2) * x ^ tri k + 1 * x ^ tri k := by rw [Nat.one_mul]
      _ = ((x - 2) + 1) * x ^ tri k := (Nat.add_mul (x - 2) 1 (x ^ tri k)).symm
      _ = (x - 1) * x ^ tri k := by congr 1; omega
  omega

/-- Cleared-denominator q-binomial upper bound (valid for all `x ≥ 2`, `k ≤ n`). -/
theorem qbin_upper_bound_cleared {x n k : Nat} (hx : 2 ≤ x) (_hk : k ≤ n) :
    (x - 2) * prodPowSubOne x (n - k + 1) k ≤
      (x - 1) * x ^ (k * (n - k)) * prodPowSubOne x 1 k := by
  have hnum : prodPowSubOne x (n - k + 1) k ≤ x ^ (k * (n - k)) * x ^ tri k := by
    rw [← prodPow_one_eq, ← prodPow_shift_eq]
    exact prodPowSubOne_le_prodPow x (n - k + 1) k
  have hden := denom_lower_bound hx k
  calc (x - 2) * prodPowSubOne x (n - k + 1) k
      ≤ (x - 2) * (x ^ (k * (n - k)) * x ^ tri k) := Nat.mul_le_mul_left _ hnum
    _ = x ^ (k * (n - k)) * ((x - 2) * x ^ tri k) := by ac_rfl
    _ ≤ x ^ (k * (n - k)) * ((x - 1) * prodPowSubOne x 1 k) := Nat.mul_le_mul_left _ hden
    _ = (x - 1) * x ^ (k * (n - k)) * prodPowSubOne x 1 k := by ac_rfl

/-- Exact q-binomial upper bound for any `b` satisfying
`b * ∏_{j=1}^k (x^j - 1) = ∏_{j=1}^k (x^{n-k+j} - 1)`. -/
theorem qbin_upper_bound {x n k b : Nat} (hx : 2 ≤ x) (hk : k ≤ n)
    (hb : b * prodPowSubOne x 1 k = prodPowSubOne x (n - k + 1) k) :
    (x - 2) * b ≤ (x - 1) * x ^ (k * (n - k)) := by
  have hcl := qbin_upper_bound_cleared hx hk
  rw [← hb] at hcl
  have hpos := prodPowSubOne_pos (x := x) (start := 1) (k := k) hx (by omega)
  have hcl' : ((x - 2) * b) * prodPowSubOne x 1 k ≤
      ((x - 1) * x ^ (k * (n - k))) * prodPowSubOne x 1 k := by
    calc ((x - 2) * b) * prodPowSubOne x 1 k
        = (x - 2) * (b * prodPowSubOne x 1 k) := by ac_rfl
      _ ≤ (x - 1) * x ^ (k * (n - k)) * prodPowSubOne x 1 k := hcl
  exact Nat.le_of_mul_le_mul_right hcl' hpos

/-- Geometric partial sum identity: `(r - 1) * ∑_{j=0}^{m-1} r^j + 1 = r^m`. -/
theorem geom_pow_sum_eq (r m : Nat) (hr : 1 ≤ r) :
    (r - 1) * sumRange (fun j => r ^ j) m + 1 = r ^ m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    have hstep : (r - 1) * r ^ m + r ^ m = r ^ (m + 1) := by
      rw [sub_one_mul_add hr (r ^ m), Nat.pow_succ, Nat.mul_comm]
    simp only [sumRange, Nat.mul_add]
    omega

theorem geom_pow_sum_le (r m : Nat) (hr : 1 ≤ r) :
    (r - 1) * sumRange (fun j => r ^ j) m ≤ r ^ m := by
  have h := geom_pow_sum_eq r m hr
  omega

theorem geom_pow_rev_le (r m : Nat) (hr : 1 ≤ r) :
    (r - 1) * sumRange (fun j => r ^ (m - 1 - j)) m ≤ r ^ m := by
  rw [← sumRange_rev (fun j => r ^ j) m]
  exact geom_pow_sum_le r m hr

/-- Tail bound for step 4: if `4 * m ≤ A`, then
`(q^4 - 1) * ∑_{t=1}^m q^(A - 4t) ≤ q^A`. -/
theorem tail_step4_bound {q A m : Nat} (hq : 1 ≤ q) (hAm : 4 * m ≤ A) :
    (q ^ 4 - 1) * sumRange (fun t => q ^ (A - 4 * (t + 1))) m ≤ q ^ A := by
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq
  have hfactor : sumRange (fun t => q ^ (A - 4 * (t + 1))) m =
      q ^ (A - 4 * m) * sumRange (fun t => (q ^ 4) ^ (m - 1 - t)) m := by
    rw [sumRange_mul_left]
    refine sumRange_congr (fun t ht => ?_)
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  rw [hfactor]
  have hgp := geom_pow_rev_le (q ^ 4) m hq4
  calc (q ^ 4 - 1) * (q ^ (A - 4 * m) * sumRange (fun t => (q ^ 4) ^ (m - 1 - t)) m)
      = q ^ (A - 4 * m) * ((q ^ 4 - 1) * sumRange (fun t => (q ^ 4) ^ (m - 1 - t)) m) := by
          ac_rfl
    _ ≤ q ^ (A - 4 * m) * (q ^ 4) ^ m := Nat.mul_le_mul_left _ hgp
    _ = q ^ (A - 4 * m + 4 * m) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ = q ^ A := by congr 1; omega

/-- Tail bound for step 8: if `8 * m ≤ A`, then
`(q^8 - 1) * ∑_{t=1}^m q^(A - 8t) ≤ q^A`. -/
theorem tail_step8_bound {q A m : Nat} (hq : 1 ≤ q) (hAm : 8 * m ≤ A) :
    (q ^ 8 - 1) * sumRange (fun t => q ^ (A - 8 * (t + 1))) m ≤ q ^ A := by
  have hq8 : 1 ≤ q ^ 8 := Nat.one_le_pow 8 q hq
  have hfactor : sumRange (fun t => q ^ (A - 8 * (t + 1))) m =
      q ^ (A - 8 * m) * sumRange (fun t => (q ^ 8) ^ (m - 1 - t)) m := by
    rw [sumRange_mul_left]
    refine sumRange_congr (fun t ht => ?_)
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  rw [hfactor]
  have hgp := geom_pow_rev_le (q ^ 8) m hq8
  calc (q ^ 8 - 1) * (q ^ (A - 8 * m) * sumRange (fun t => (q ^ 8) ^ (m - 1 - t)) m)
      = q ^ (A - 8 * m) * ((q ^ 8 - 1) * sumRange (fun t => (q ^ 8) ^ (m - 1 - t)) m) := by
          ac_rfl
    _ ≤ q ^ (A - 8 * m) * (q ^ 8) ^ m := Nat.mul_le_mul_left _ hgp
    _ = q ^ (A - 8 * m + 8 * m) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ = q ^ A := by congr 1; omega

/-- Exact power expansions for `u + 2` and `u + 3` so polynomial certificates close cleanly. -/
private theorem sq_u2 (u : Nat) : (u + 2) ^ 2 = u ^ 2 + 4 * u + 4 := by
  have h : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  simpa [Nat.pow_succ, Nat.pow_zero] using h

private theorem cube_u2 (u : Nat) : (u + 2) ^ 3 = u ^ 3 + 6 * u ^ 2 + 12 * u + 8 := by
  have h1 : (u + 2) ^ 3 = (u + 2) ^ 2 * (u + 2) := Nat.pow_succ _ 2
  rw [h1, sq_u2, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h2 : u ^ 2 * u = u ^ 3 := (Nat.pow_succ u 2).symm
  have h3 : (4 * u) * u = 4 * u ^ 2 := by
    rw [Nat.mul_assoc, show u * u = u ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3]
  omega

private theorem pow4_u2 (u : Nat) :
    (u + 2) ^ 4 = u ^ 4 + 8 * u ^ 3 + 24 * u ^ 2 + 32 * u + 16 := by
  have h1 : (u + 2) ^ 4 = (u + 2) ^ 3 * (u + 2) := Nat.pow_succ _ 3
  rw [h1, cube_u2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : u ^ 3 * u = u ^ 4 := (Nat.pow_succ u 3).symm
  have h3 : (6 * u ^ 2) * u = 6 * u ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 2]
  have h4 : (12 * u) * u = 12 * u ^ 2 := by
    rw [Nat.mul_assoc, show u * u = u ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4]
  omega

private theorem pow5_u2 (u : Nat) :
    (u + 2) ^ 5 = u ^ 5 + 10 * u ^ 4 + 40 * u ^ 3 + 80 * u ^ 2 + 80 * u + 32 := by
  have h1 : (u + 2) ^ 5 = (u + 2) ^ 4 * (u + 2) := Nat.pow_succ _ 4
  rw [h1, pow4_u2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : u ^ 4 * u = u ^ 5 := (Nat.pow_succ u 4).symm
  have h3 : (8 * u ^ 3) * u = 8 * u ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 3]
  have h4 : (24 * u ^ 2) * u = 24 * u ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 2]
  have h5 : (32 * u) * u = 32 * u ^ 2 := by
    rw [Nat.mul_assoc, show u * u = u ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4, h5]
  omega

private theorem pow6_u2 (u : Nat) :
    (u + 2) ^ 6 = u ^ 6 + 12 * u ^ 5 + 60 * u ^ 4 + 160 * u ^ 3 + 240 * u ^ 2 + 192 * u + 64 := by
  have h1 : (u + 2) ^ 6 = (u + 2) ^ 5 * (u + 2) := Nat.pow_succ _ 5
  rw [h1, pow5_u2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : u ^ 5 * u = u ^ 6 := (Nat.pow_succ u 5).symm
  have h3 : (10 * u ^ 4) * u = 10 * u ^ 5 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 4]
  have h4 : (40 * u ^ 3) * u = 40 * u ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 3]
  have h5 : (80 * u ^ 2) * u = 80 * u ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ u 2]
  have h6 : (80 * u) * u = 80 * u ^ 2 := by
    rw [Nat.mul_assoc, show u * u = u ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4, h5, h6]
  omega

/-- Key exponent identities for the Gaussian sums `E_n` and `O_n`. -/
theorem exp_even_id (m t : Nat) (ht : t ≤ m) :
    4 * (m - t) * (m + t) + 4 * t * t = (2 * m) * (2 * m) := by
  have hm : m = (m - t) + t := by omega
  have h1 : (m - t) * (m + t) + t * t = m * m := by
    calc (m - t) * (m + t) + t * t
        = (m - t) * m + (m - t) * t + t * t := by rw [Nat.mul_add]
      _ = (m - t) * m + ((m - t) + t) * t := by rw [Nat.add_assoc, Nat.add_mul]
      _ = (m - t) * m + m * t := by rw [← hm]
      _ = ((m - t) + t) * m := by rw [Nat.mul_comm m t, ← Nat.add_mul]
      _ = m * m := by rw [← hm]
  calc 4 * (m - t) * (m + t) + 4 * t * t
      = 4 * ((m - t) * (m + t) + t * t) := by
          simp only [Nat.mul_add, Nat.mul_assoc]
    _ = 4 * (m * m) := by rw [h1]
    _ = (2 * m) * (2 * m) := by ac_rfl

theorem exp_odd_id (m t : Nat) (ht : t ≤ m) :
    4 * (m - t) * (m + 1 + t) + 4 * t * (t + 1) = (2 * m + 1) * (2 * m + 1) - 1 := by
  have hm : m = (m - t) + t := by omega
  have h1 : (m - t) * (m + 1 + t) + t * (t + 1) = m * (m + 1) := by
    calc (m - t) * (m + 1 + t) + t * (t + 1)
        = (m - t) * (m + 1) + (m - t) * t + (t * t + t) := by
            rw [Nat.mul_add (m - t) (m + 1) t, Nat.mul_add t t 1, Nat.mul_one]
      _ = (m - t) * (m + 1) + (((m - t) + t) * t + t) := by
            rw [Nat.add_mul]; omega
      _ = (m - t) * (m + 1) + (m * t + t) := by rw [← hm]
      _ = (m - t) * (m + 1) + (m + 1) * t := by
            congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      _ = ((m - t) + t) * (m + 1) := by rw [Nat.mul_comm (m + 1) t, ← Nat.add_mul]
      _ = m * (m + 1) := by rw [← hm]
  have h2 : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
    omega
  rw [h2, Nat.add_sub_cancel]
  calc 4 * (m - t) * (m + 1 + t) + 4 * t * (t + 1)
      = 4 * ((m - t) * (m + 1 + t) + t * (t + 1)) := by
          simp only [Nat.mul_add, Nat.mul_assoc]
    _ = 4 * (m * (m + 1)) := by rw [h1]

theorem tail_even_ineq (t : Nat) (ht : 1 ≤ t) : 4 * t ≤ 4 * t * t := by
  calc 4 * t = 4 * t * 1 := (Nat.mul_one _).symm
    _ ≤ 4 * t * t := Nat.mul_le_mul_left _ ht

theorem tail_odd_ineq (t : Nat) (ht : 1 ≤ t) : 8 * t ≤ 4 * t * (t + 1) := by
  have h : 2 ≤ t + 1 := by omega
  calc 8 * t = 4 * t * 2 := by rw [Nat.mul_comm (4 * t) 2, ← Nat.mul_assoc]
    _ ≤ 4 * t * (t + 1) := Nat.mul_le_mul_left _ h

theorem tail_so_minus_ineq (t : Nat) (ht : 1 ≤ t) : 4 * t - 2 ≤ 4 * t * t - 2 * t := by
  cases t with
  | zero => omega
  | succ s =>
    have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have h4 : 4 * (s + 1) * (s + 1) = 4 * ((s + 1) * (s + 1)) := Nat.mul_assoc 4 (s + 1) (s + 1)
    rw [h4, hsq]
    omega

theorem tail_so_plus_ineq (t : Nat) (ht : 1 ≤ t) : 4 * t + 2 ≤ 4 * t * t + 2 * t := by
  have h := tail_even_ineq t ht
  omega

/-- Algebraic polynomial positivity certificate for `SO(2n+1, F_q)`:
`2 q^5 - q^4 - 2 q^3 - 2 q^2 - 4 q - 3 > 0` for all `q ≥ 2`. -/
theorem so_poly_pos (q : Nat) (hq : 2 ≤ q) :
    q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + 4 * q + 3 < 2 * q ^ 5 := by
  obtain ⟨u, rfl⟩ := (⟨q - 2, by omega⟩ : ∃ u, q = u + 2)
  rw [pow5_u2, pow4_u2, cube_u2, sq_u2]
  omega

/-- Algebraic polynomial positivity certificate for `E_{2m}(q)`:
`q^3 + 2 q^2 + 2 q + 1 < q^5` for all `q ≥ 2`. -/
theorem even_poly_pos (q : Nat) (hq : 2 ≤ q) :
    q ^ 3 + 2 * q ^ 2 + 2 * q + 1 < q ^ 5 := by
  obtain ⟨u, rfl⟩ := (⟨q - 2, by omega⟩ : ∃ u, q = u + 2)
  rw [pow5_u2, cube_u2, sq_u2]
  omega

/-- One-line cubic positivity certificate for `GO^{±,o}(2n, F_q)`:
`4 q < q^3 + 1` for all `q ≥ 2`. -/
theorem go_poly_pos (q : Nat) (hq : 2 ≤ q) : 4 * q < q ^ 3 + 1 := by
  have h4 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have hq3 : 4 * q ≤ q ^ 3 := by
    calc 4 * q ≤ (q * q) * q := Nat.mul_le_mul_right q h4
      _ = q ^ 3 := by simp [Nat.pow_succ]
  omega

/-- Cleared-denominator inequality `C_even(q) < (q+1)^2 / q^2` for all `q ≥ 2`. -/
theorem c_even_lt_target (q : Nat) (hq : 2 ≤ q) :
    q ^ 2 * (q ^ 4 + 1) < (q + 1) ^ 2 * (q ^ 2 - 2) * (q ^ 2 + 1) := by
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
  have hq6 : q ^ 6 = q ^ 2 * q ^ 4 := by rw [← Nat.pow_add]
  have hlhs : q ^ 2 * (q ^ 4 + 1) = q ^ 6 + q ^ 2 := by rw [Nat.mul_add, Nat.mul_one, hq6]
  have hprod : (q ^ 2 - 2) * (q ^ 2 + 1) + (q ^ 2 + 2) = q ^ 4 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, ← hq4]
    have : 2 * q ^ 2 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hrhs_id : (q + 1) ^ 2 * (q ^ 2 - 2) * (q ^ 2 + 1) + 2 * (q ^ 3 + 2 * q ^ 2 + 2 * q + 1) =
      q ^ 6 + 2 * q ^ 5 + q ^ 2 := by
    have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by
      have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      simpa [Nat.pow_succ, Nat.pow_zero] using this
    have hp : (q ^ 2 - 2) * (q ^ 2 + 1) = q ^ 4 - q ^ 2 - 2 := by omega
    rw [Nat.mul_assoc, hp, hsq]
    have hsub_le : q ^ 2 + 2 ≤ q ^ 4 := by
      have : 4 * q ^ 2 ≤ q ^ 4 := by
        rw [hq4]; exact Nat.mul_le_mul_right _ hq2_ge4
      omega
    have hstep1 : (q ^ 2 + 2 * q + 1) * (q ^ 4 - (q ^ 2 + 2)) +
        (q ^ 2 + 2 * q + 1) * (q ^ 2 + 2) = (q ^ 2 + 2 * q + 1) * q ^ 4 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hsub_le]
    have hq5 : q ^ 5 = q * q ^ 4 := by
      calc q ^ 5 = q ^ 4 * q := Nat.pow_succ q 4
        _ = q * q ^ 4 := Nat.mul_comm _ _
    have hterm1 : (q ^ 2 + 2 * q + 1) * q ^ 4 = q ^ 6 + 2 * q ^ 5 + q ^ 4 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hq6, Nat.mul_assoc, ← hq5]
    have hterm2 : (q ^ 2 + 2 * q + 1) * (q ^ 2 + 2) =
        q ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 + 4 * q + 2 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have hq3 : q ^ 3 = q * q ^ 2 := by
        calc q ^ 3 = q ^ 2 * q := Nat.pow_succ q 2
          _ = q * q ^ 2 := Nat.mul_comm _ _
      rw [← hq4, Nat.mul_assoc 2 q (q ^ 2), ← hq3]
      omega
    have hsub_eq : q ^ 4 - q ^ 2 - 2 = q ^ 4 - (q ^ 2 + 2) := by omega
    rw [hsub_eq]
    omega
  have hpos := even_poly_pos q hq
  omega

/-- Cleared-denominator inequality `C_SO(q) < (q+1)^2 / q^2` for all `q ≥ 2`. -/
theorem c_so_lt_target (q : Nat) (hq : 2 ≤ q) :
    q ^ 6 + q ^ 4 + 1 < (q + 1) ^ 2 * (q ^ 2 - 2) * (q ^ 2 + 1) + q ^ 2 := by
  have hev := c_even_lt_target q hq
  have hpos := so_poly_pos q hq
  have hpos_ev := even_poly_pos q hq
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
  have hq6 : q ^ 6 = q ^ 2 * q ^ 4 := by rw [← Nat.pow_add]
  have hq5 : q ^ 5 = q * q ^ 4 := by
    calc q ^ 5 = q ^ 4 * q := Nat.pow_succ q 4
      _ = q * q ^ 4 := Nat.mul_comm _ _
  have hq3 : q ^ 3 = q * q ^ 2 := by
    calc q ^ 3 = q ^ 2 * q := Nat.pow_succ q 2
      _ = q * q ^ 2 := Nat.mul_comm _ _
  have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by
    have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    simpa [Nat.pow_succ, Nat.pow_zero] using this
  have hp : (q ^ 2 - 2) * (q ^ 2 + 1) = q ^ 4 - (q ^ 2 + 2) := by
    have : (q ^ 2 - 2) * (q ^ 2 + 1) + (q ^ 2 + 2) = q ^ 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, ← hq4]
      have : 2 * q ^ 2 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hsub_le : q ^ 2 + 2 ≤ q ^ 4 := by
    have : 4 * q ^ 2 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ hq2_ge4
    omega
  have hstep1 : (q ^ 2 + 2 * q + 1) * (q ^ 4 - (q ^ 2 + 2)) +
      (q ^ 2 + 2 * q + 1) * (q ^ 2 + 2) = (q ^ 2 + 2 * q + 1) * q ^ 4 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsub_le]
  have hterm1 : (q ^ 2 + 2 * q + 1) * q ^ 4 = q ^ 6 + 2 * q ^ 5 + q ^ 4 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hq6, Nat.mul_assoc, ← hq5]
  have hterm2 : (q ^ 2 + 2 * q + 1) * (q ^ 2 + 2) =
      q ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 + 4 * q + 2 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      ← hq4, Nat.mul_assoc 2 q (q ^ 2), ← hq3]
    omega
  rw [Nat.mul_assoc, hp, hsq]
  omega

/-- Cleared-denominator inequality `C_GO(q) < (q+1)^2 / q^2` for all `q ≥ 2`. -/
theorem c_go_lt_target (q : Nat) (hq : 2 ≤ q) :
    (q - 1) * (q + 1) * (q ^ 3 + q ^ 2 + 1) <
      q * (q + 1) ^ 2 * (q ^ 2 - 2) + (q - 1) * (q + 1) * q := by
  have hpos_go := go_poly_pos q hq
  have hinner : (q - 1) * (q ^ 3 + q ^ 2 + 1) < q * (q + 1) * (q ^ 2 - 2) + (q - 1) * q := by
    have hq3 : q ^ 3 = q * q ^ 2 := by
      calc q ^ 3 = q ^ 2 * q := Nat.pow_succ q 2
        _ = q * q ^ 2 := Nat.mul_comm _ _
    have hq4 : q ^ 4 = q * q ^ 3 := by
      calc q ^ 4 = q ^ 3 * q := Nat.pow_succ q 3
        _ = q * q ^ 3 := Nat.mul_comm _ _
    have hlhs : (q - 1) * (q ^ 3 + q ^ 2 + 1) + (q ^ 3 + q ^ 2 + 1) =
        q ^ 4 + q ^ 3 + q := by
      rw [sub_one_mul_add (by omega : 1 ≤ q), Nat.mul_add, Nat.mul_add, Nat.mul_one, ← hq4, ← hq3]
    have hq2_ge4 : 4 ≤ q ^ 2 := by
      have : 4 ≤ q * q := Nat.mul_le_mul hq hq
      simpa [Nat.pow_succ] using this
    have hrhs1 : q * (q + 1) * (q ^ 2 - 2) + q * (q + 1) * 2 = q * (q + 1) * q ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ q ^ 2)]
    have hrhs2 : q * (q + 1) * q ^ 2 = q ^ 4 + q ^ 3 := by
      have hsq : q * q = q ^ 2 := by simp [Nat.pow_succ]
      have hq4' : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Nat.pow_add]
      calc q * (q + 1) * q ^ 2
          = (q * q + q) * q ^ 2 := by rw [Nat.mul_add, Nat.mul_one]
        _ = (q ^ 2 + q) * q ^ 2 := by rw [hsq]
        _ = q ^ 2 * q ^ 2 + q * q ^ 2 := Nat.add_mul _ _ _
        _ = q ^ 4 + q ^ 3 := by rw [hq4', ← hq3]
    have hrhs3 : q * (q + 1) * 2 = 2 * q ^ 2 + 2 * q := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have : q * q = q ^ 2 := by simp [Nat.pow_succ]
      rw [this]; omega
    have hsub_q : (q - 1) * q + q = q ^ 2 := by
      rw [sub_one_mul_add (by omega : 1 ≤ q)]; simp [Nat.pow_succ]
    omega
  have hmul := Nat.mul_lt_mul_of_pos_left hinner (by omega : 0 < q + 1)
  calc (q - 1) * (q + 1) * (q ^ 3 + q ^ 2 + 1)
      = (q + 1) * ((q - 1) * (q ^ 3 + q ^ 2 + 1)) := by ac_rfl
    _ < (q + 1) * (q * (q + 1) * (q ^ 2 - 2) + (q - 1) * q) := hmul
    _ = q * (q + 1) ^ 2 * (q ^ 2 - 2) + (q - 1) * (q + 1) * q := by
          rw [Nat.mul_add, show (q + 1) ^ 2 = (q + 1) * (q + 1) by simp [Nat.pow_succ]]
          ac_rfl

/-- Sharper `C_even(q) < 1 + 1/q` for all `q ≥ 3` (used for disconnected-center `SO^{±}(4l, F_q)`). -/
theorem c_even_lt_one_plus_inv_q (q : Nat) (hq : 3 ≤ q) :
    q * (q ^ 4 + 1) < (q + 1) * (q ^ 2 - 2) * (q ^ 2 + 1) := by
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have : 9 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  have hq3 : q ^ 3 = q * q ^ 2 := by
    calc q ^ 3 = q ^ 2 * q := Nat.pow_succ q 2
      _ = q * q ^ 2 := Nat.mul_comm _ _
  have hq4 : q ^ 4 = q * q ^ 3 := by
    calc q ^ 4 = q ^ 3 * q := Nat.pow_succ q 3
      _ = q * q ^ 3 := Nat.mul_comm _ _
  have hq5 : q ^ 5 = q * q ^ 4 := by
    calc q ^ 5 = q ^ 4 * q := Nat.pow_succ q 4
      _ = q * q ^ 4 := Nat.mul_comm _ _
  have hp : (q ^ 2 - 2) * (q ^ 2 + 1) = q ^ 4 - (q ^ 2 + 2) := by
    have : (q ^ 2 - 2) * (q ^ 2 + 1) + (q ^ 2 + 2) = q ^ 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
      have h4 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Nat.pow_add]
      have : 2 * q ^ 2 ≤ q ^ 4 := by rw [← h4]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hsub_le : q ^ 2 + 2 ≤ q ^ 4 := by
    have : 9 * q ^ 2 ≤ q ^ 4 := by
      calc 9 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ hq2_ge9
        _ = q ^ 4 := by rw [← Nat.pow_add]
    omega
  have hstep1 : (q + 1) * (q ^ 4 - (q ^ 2 + 2)) + (q + 1) * (q ^ 2 + 2) = (q + 1) * q ^ 4 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsub_le]
  have hterm1 : (q + 1) * q ^ 4 = q ^ 5 + q ^ 4 := by rw [Nat.add_mul, Nat.one_mul, ← hq5]
  have hterm2 : (q + 1) * (q ^ 2 + 2) = q ^ 3 + q ^ 2 + 2 * q + 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← hq3]; omega
  have hlhs : q * (q ^ 4 + 1) = q ^ 5 + q := by rw [Nat.mul_add, Nat.mul_one, ← hq5]
  have hdom : q ^ 3 + q ^ 2 + 3 * q + 2 < q ^ 4 := by
    have hq4_ge : 3 * q ^ 3 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ hq
    have hq3_ge : 3 * q ^ 2 ≤ q ^ 3 := by rw [hq3]; exact Nat.mul_le_mul_right _ hq
    have hq2_ge : 3 * q ≤ q ^ 2 := by
      have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
      simpa [Nat.pow_succ] using this
    omega
  rw [Nat.mul_assoc, hp, hlhs]
  omega

/-- Sharper-to-conjectured exponent comparisons. -/
theorem so_sharp_le_conj (n q : Nat) (hn : 2 ≤ n) (_hq : 2 ≤ q) :
    q ^ (n * n + n - 2) * (q + 1) ^ 2 ≤ q ^ (n * n) * (q + 1) ^ n := by
  have heq1 : n * n + n - 2 = n * n + (n - 2) := by omega
  have heq2 : n = (n - 2) + 2 := by omega
  have hqp : q ^ (n - 2) ≤ (q + 1) ^ (n - 2) := Nat.pow_le_pow_left (by omega) _
  calc q ^ (n * n + n - 2) * (q + 1) ^ 2
      = q ^ (n * n) * q ^ (n - 2) * (q + 1) ^ 2 := by rw [heq1, Nat.pow_add]
    _ ≤ q ^ (n * n) * (q + 1) ^ (n - 2) * (q + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqp)
    _ = q ^ (n * n) * ((q + 1) ^ (n - 2) * (q + 1) ^ 2) := by rw [Nat.mul_assoc]
    _ = q ^ (n * n) * (q + 1) ^ n := by rw [← Nat.pow_add, ← heq2]

theorem go_sharp_le_conj (n q : Nat) (hn : 1 ≤ n) (_hq : 2 ≤ q) :
    q ^ (n * n - 1) * (q + 1) ^ 2 ≤ q ^ (n * n - n) * (q + 1) ^ (n + 1) := by
  have hnn : n ≤ n * n := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
  have heq1 : n * n - 1 = (n * n - n) + (n - 1) := by omega
  have heq2 : n + 1 = (n - 1) + 2 := by omega
  have hqp : q ^ (n - 1) ≤ (q + 1) ^ (n - 1) := Nat.pow_le_pow_left (by omega) _
  calc q ^ (n * n - 1) * (q + 1) ^ 2
      = q ^ (n * n - n) * q ^ (n - 1) * (q + 1) ^ 2 := by rw [heq1, Nat.pow_add]
    _ ≤ q ^ (n * n - n) * (q + 1) ^ (n - 1) * (q + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqp)
    _ = q ^ (n * n - n) * ((q + 1) ^ (n - 1) * (q + 1) ^ 2) := by rw [Nat.mul_assoc]
    _ = q ^ (n * n - n) * (q + 1) ^ (n + 1) := by rw [← Nat.pow_add, ← heq2]

/-- `n = 1` bounds for `SO(3, F_q)` and `GO^{±,o}(2, F_q)`. -/
theorem so_n1_bound (q : Nat) (hq : 2 ≤ q) : q ^ 2 + 1 < q * (q + 1) := by
  have hsq : q ^ 2 = q * q := by simp [Nat.pow_succ]
  rw [hsq, Nat.mul_add, Nat.mul_one]
  omega

theorem go_n1_plus_bound (q : Nat) (_hq : 2 ≤ q) : (q - 1) ^ 2 < (q + 1) ^ 2 :=
  Nat.pow_lt_pow_left (by omega) (by omega)

theorem go_n1_minus_bound (q : Nat) (_hq : 2 ≤ q) : q ^ 2 - 1 < (q + 1) ^ 2 := by
  have : q ^ 2 < (q + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

/-- Exact product formula for `GL(n, F_q)`: `∏_{i=1}^n (q^i - (i mod 2))`. -/
def sumGL (n q : Nat) : Nat :=
  match n with
  | 0 => 1
  | n' + 1 => sumGL n' q * (q ^ (n' + 1) - (n' + 1) % 2)

/-- Exact product formula for `U(n, F_{q^2})`: `∏_{i=1}^n (q^i + (i mod 2))`. -/
def sumU (n q : Nat) : Nat :=
  match n with
  | 0 => 1
  | n' + 1 => sumU n' q * (q ^ (n' + 1) + (n' + 1) % 2)

/-- Unconditional bound for `GL(n, F_q)` for all `n ≥ 1`, `q ≥ 2`. -/
theorem gl_bound_all_n_q (n q : Nat) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    sumGL n q < q ^ (n * (n - 1) / 2) * (q + 1) ^ n := by
  have hlt_clean : ∀ m, 1 ≤ m → sumGL m q < q ^ tri m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [sumGL, tri, Nat.one_mul]
        show q ^ 1 - 1 < q ^ 1
        rw [Nat.pow_one]
        omega
      | succ k =>
        have hprev := ih (by omega)
        have hpos_f : 0 < q ^ (k + 2) - (k + 2) % 2 := by
          have : 2 ≤ q ^ (k + 2) := by
            calc 2 ≤ q := hq
              _ = q ^ 1 := (Nat.pow_one q).symm
              _ ≤ q ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc sumGL (k + 2) q
            = sumGL (k + 1) q * (q ^ (k + 2) - (k + 2) % 2) := rfl
          _ < q ^ tri (k + 1) * (q ^ (k + 2) - (k + 2) % 2) :=
              Nat.mul_lt_mul_of_pos_right hprev hpos_f
          _ ≤ q ^ tri (k + 1) * q ^ (k + 2) :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = q ^ tri (k + 2) := by rw [← Nat.pow_add, ← tri_succ]
  have htri_le : q ^ tri n ≤ q ^ (n * (n - 1) / 2) * (q + 1) ^ n := by
    rw [tri_sub_n n hn, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n)
  exact Nat.lt_of_lt_of_le (hlt_clean n hn) htri_le

/-- For `i ≥ 1` and `q ≥ 1`, `q^i + 1 ≤ q^(i-1) * (q + 1)`. -/
theorem pow_add_one_le (i q : Nat) (hi : 1 ≤ i) (hq : 1 ≤ q) :
    q ^ i + 1 ≤ q ^ (i - 1) * (q + 1) := by
  have heq : q ^ i = q ^ (i - 1) * q := by
    cases i with
    | zero => omega
    | succ j => simp [Nat.pow_succ]
  rw [heq, Nat.mul_add, Nat.mul_one]
  have hp : 1 ≤ q ^ (i - 1) := Nat.one_le_pow _ q hq
  omega

/-- Strict inequality for `i ≥ 2` and `q ≥ 2`: `q^i + 1 < q^(i-1) * (q + 1)`. -/
theorem pow_add_one_lt (i q : Nat) (hi : 2 ≤ i) (hq : 2 ≤ q) :
    q ^ i + 1 < q ^ (i - 1) * (q + 1) := by
  have heq : q ^ i = q ^ (i - 1) * q := by
    cases i with
    | zero => omega
    | succ j => simp [Nat.pow_succ]
  rw [heq, Nat.mul_add, Nat.mul_one]
  have hp : 2 ≤ q ^ (i - 1) := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (Nat.pow_one q).symm
      _ ≤ q ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Unconditional bound for `U(n, F_{q^2})` for all `n ≥ 0`, `q ≥ 2`. -/
theorem u_bound_all_n_q (n q : Nat) (hq : 2 ≤ q) :
    sumU n q ≤ q ^ (n * (n - 1) / 2) * (q + 1) ^ n := by
  induction n with
  | zero => simp [sumU]
  | succ m ih =>
    have hf : q ^ (m + 1) + (m + 1) % 2 ≤ q ^ m * (q + 1) := by
      have h1 := pow_add_one_le (m + 1) q (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      omega
    calc sumU (m + 1) q
        = sumU m q * (q ^ (m + 1) + (m + 1) % 2) := rfl
      _ ≤ (q ^ (m * (m - 1) / 2) * (q + 1) ^ m) * (q ^ m * (q + 1)) :=
          Nat.mul_le_mul ih hf
      _ = (q ^ (m * (m - 1) / 2) * q ^ m) * ((q + 1) ^ m * (q + 1)) := by ac_rfl
      _ = q ^ ((m + 1) * ((m + 1) - 1) / 2) * (q + 1) ^ (m + 1) := by
          simp only [Nat.add_sub_cancel]
          rw [← Nat.pow_add, ← half_prod_succ m, ← Nat.pow_succ]

/-- Exact equality characterization for `U(n, F_{q^2})`: equality holds iff `n = 1`. -/
theorem u_eq_iff_n1 (n q : Nat) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    sumU n q = q ^ (n * (n - 1) / 2) * (q + 1) ^ n ↔ n = 1 := by
  constructor
  · intro heq
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        have hpos_u : ∀ j, 0 < sumU j q := by
          intro j
          induction j with
          | zero => simp [sumU]
          | succ t ih =>
            simp only [sumU]
            exact Nat.mul_pos ih (by have := Nat.pow_pos (a := q) (n := t + 1) (by omega); omega)
        have hf_lt : q ^ (k + 2) + (k + 2) % 2 < q ^ (k + 1) * (q + 1) := by
          have h1 := pow_add_one_lt (k + 2) q (by omega) hq
          have hsub : k + 2 - 1 = k + 1 := by omega
          rw [hsub] at h1
          omega
        have hih := u_bound_all_n_q (k + 1) q hq
        have hlt : sumU (k + 2) q < q ^ ((k + 2) * (k + 2 - 1) / 2) * (q + 1) ^ (k + 2) := by
          calc sumU (k + 2) q
              = sumU (k + 1) q * (q ^ (k + 2) + (k + 2) % 2) := rfl
            _ < sumU (k + 1) q * (q ^ (k + 1) * (q + 1)) :=
                Nat.mul_lt_mul_of_pos_left hf_lt (hpos_u (k + 1))
            _ ≤ (q ^ ((k + 1) * k / 2) * (q + 1) ^ (k + 1)) * (q ^ (k + 1) * (q + 1)) :=
                Nat.mul_le_mul_right _ hih
            _ = (q ^ ((k + 1) * k / 2) * q ^ (k + 1)) * ((q + 1) ^ (k + 1) * (q + 1)) := by ac_rfl
            _ = q ^ ((k + 2) * (k + 2 - 1) / 2) * (q + 1) ^ (k + 2) := by
                have hsub : k + 2 - 1 = k + 1 := by omega
                have hhp : (k + 1 + 1) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := half_prod_succ (k + 1)
                rw [hsub, ← Nat.pow_add, ← Nat.pow_succ]
                rw [hhp]
        exact absurd heq (Nat.ne_of_lt hlt)
  · intro hn1
    rw [hn1]
    simp [sumU]

/-- Products appearing in the exact character degree sum formula of `GSp(2n, F_q)`. -/
def gspProd1 (n q : Nat) : Nat :=
  match n with
  | 0 => 1
  | n' + 1 => gspProd1 n' q * (q ^ (n' + 1) + 1)

def gspProd2 (n q : Nat) : Nat :=
  match n with
  | 0 => 1
  | n' + 1 =>
    if (n' + 1) % 2 == 1 then gspProd2 n' q * (q ^ (n' + 1) - 1)
    else gspProd2 n' q * (q ^ (n' + 1) + 1)

theorem gspProd2_le_gspProd1 (n q : Nat) : gspProd2 n q ≤ gspProd1 n q := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [gspProd1, gspProd2]
    split
    · exact Nat.mul_le_mul ih (by omega)
    · exact Nat.mul_le_mul ih (Nat.le_refl _)

theorem gspProd1_le (n q : Nat) (hq : 1 ≤ q) :
    gspProd1 n q ≤ q ^ (n * (n - 1) / 2) * (q + 1) ^ n := by
  induction n with
  | zero => simp [gspProd1]
  | succ m ih =>
    have hf := pow_add_one_le (m + 1) q (by omega) hq
    simp only [Nat.add_sub_cancel] at hf
    calc gspProd1 (m + 1) q
        = gspProd1 m q * (q ^ (m + 1) + 1) := rfl
      _ ≤ (q ^ (m * (m - 1) / 2) * (q + 1) ^ m) * (q ^ m * (q + 1)) :=
          Nat.mul_le_mul ih hf
      _ = (q ^ (m * (m - 1) / 2) * q ^ m) * ((q + 1) ^ m * (q + 1)) := by ac_rfl
      _ = q ^ ((m + 1) * ((m + 1) - 1) / 2) * (q + 1) ^ (m + 1) := by
          simp only [Nat.add_sub_cancel]
          rw [← Nat.pow_add, ← half_prod_succ m, ← Nat.pow_succ]

/-- Unconditional cleared-denominator bound for `GSp(2n, F_q)` (all `n ≥ 1, q ≥ 2`). -/
theorem gsp_bound_all_n_q (n q : Nat) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    q ^ tri n * (q - 1) * (gspProd1 n q + gspProd2 n q) <
      2 * q ^ (n * n) * (q + 1) ^ (n + 1) := by
  have hp1 := gspProd1_le n q (by omega)
  have hp2 := Nat.le_trans (gspProd2_le_gspProd1 n q) hp1
  have hsum : gspProd1 n q + gspProd2 n q ≤ 2 * (q ^ (n * (n - 1) / 2) * (q + 1) ^ n) := by
    omega
  have htri_add := tri_add_prev n hn
  have hpos_rhs : 0 < 2 * q ^ (n * n) * (q + 1) ^ n :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  calc q ^ tri n * (q - 1) * (gspProd1 n q + gspProd2 n q)
      ≤ q ^ tri n * (q - 1) * (2 * (q ^ (n * (n - 1) / 2) * (q + 1) ^ n)) :=
          Nat.mul_le_mul_left _ hsum
    _ = (q - 1) * (2 * (q ^ tri n * q ^ (n * (n - 1) / 2)) * (q + 1) ^ n) := by ac_rfl
    _ = (q - 1) * (2 * q ^ (n * n) * (q + 1) ^ n) := by
          rw [← Nat.pow_add, htri_add]
    _ < (q + 1) * (2 * q ^ (n * n) * (q + 1) ^ n) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos_rhs
    _ = 2 * q ^ (n * n) * (q + 1) ^ (n + 1) := by
          rw [Nat.pow_succ]; ac_rfl

/-- Even-sum bound for `n = 2m` (all `m ≥ 0`, `q ≥ 2`). -/
theorem even_sum_even_bound (m q : Nat) (hq : 2 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ 2 * m →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (2 * m - k + 1) k) :
    (q ^ 2 - 2) * (q ^ 2 + 1) *
      sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b k) (2 * m + 1) ≤
      q ^ ((2 * m) * (2 * m)) * (q ^ 4 + 1) := by
  have hq2_eq : q ^ 2 = q * q := by simp [Nat.pow_succ]
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    rw [hq2_eq]; exact Nat.mul_le_mul hq hq
  have hstep1 : (q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b k) (2 * m + 1) ≤
      (q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (2 * m - k))) (2 * m + 1) := by
    rw [sumRange_mul_left, sumRange_mul_left]
    refine sumRange_le (fun k hk => ?_)
    have hkle : k ≤ 2 * m := by omega
    have hqb := qbin_upper_bound (x := q * q) (n := 2 * m) (k := k) (b := b k)
      (by omega) hkle (hb k hkle)
    rw [← hq2_eq] at hqb
    have hpow_eq : (q ^ 2) ^ (k * (2 * m - k)) = q ^ (2 * k * (2 * m - k)) := by
      rw [← Nat.pow_mul]; congr 1; exact (Nat.mul_assoc 2 k (2 * m - k)).symm
    rw [hpow_eq] at hqb
    have hmul := Nat.mul_le_mul_left (q ^ (2 * k * (2 * m - k))) hqb
    have h4eq : 2 * k * (2 * m - k) + 2 * k * (2 * m - k) = 4 * k * (2 * m - k) := by
      have : 2 * (2 * k * (2 * m - k)) = 4 * k * (2 * m - k) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    calc (q ^ 2 - 2) * (q ^ (2 * k * (2 * m - k)) * b k)
        = q ^ (2 * k * (2 * m - k)) * ((q ^ 2 - 2) * b k) := by ac_rfl
      _ ≤ q ^ (2 * k * (2 * m - k)) * ((q ^ 2 - 1) * q ^ (2 * k * (2 * m - k))) := hmul
      _ = (q ^ 2 - 1) * (q ^ (2 * k * (2 * m - k)) * q ^ (2 * k * (2 * m - k))) := by ac_rfl
      _ = (q ^ 2 - 1) * q ^ (4 * k * (2 * m - k)) := by rw [← Nat.pow_add, h4eq]
  have hgauss : (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (2 * m - k))) (2 * m + 1) ≤
      q ^ ((2 * m) * (2 * m)) * (q ^ 4 + 1) := by
    have hsplit1 : sumRange (fun k => q ^ (4 * k * (2 * m - k))) (2 * m + 1) =
        sumRange (fun k => q ^ (4 * k * (2 * m - k))) m +
        q ^ (4 * m * m) +
        sumRange (fun i => q ^ (4 * (m + 1 + i) * (2 * m - (m + 1 + i)))) m := by
      have ha : 2 * m + 1 = (m + 1) + m := by omega
      rw [ha, sumRange_split, sumRange]
      have hm_eq : 2 * m - m = m := by omega
      rw [hm_eq]
    have hsym_left : sumRange (fun k => q ^ (4 * k * (2 * m - k))) m =
        sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m := by
      rw [sumRange_rev]
      refine sumRange_congr (fun t _ => ?_)
      congr 1
      have h1 : m - 1 - t = m - (t + 1) := by omega
      have h2 : 2 * m - (m - (t + 1)) = m + (t + 1) := by omega
      rw [h1, h2]
    have hsym_right : sumRange (fun i => q ^ (4 * (m + 1 + i) * (2 * m - (m + 1 + i)))) m =
        sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m := by
      refine sumRange_congr (fun t _ => ?_)
      congr 1
      have h1 : m + 1 + t = m + (t + 1) := by omega
      have h2 : 2 * m - (m + (t + 1)) = m - (t + 1) := by omega
      rw [h1, h2, Nat.mul_assoc, Nat.mul_comm (m + (t + 1)) (m - (t + 1)), ← Nat.mul_assoc]
    have htail_le : sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m ≤
        sumRange (fun t => q ^ ((2 * m) * (2 * m) - 4 * (t + 1))) m := by
      refine sumRange_le (fun t ht => ?_)
      apply Nat.pow_le_pow_right (by omega)
      have hid := exp_even_id m (t + 1) (by omega)
      have hineq := tail_even_ineq (t + 1) (by omega)
      omega
    have h4m_le : 4 * m ≤ (2 * m) * (2 * m) := by
      cases m with
      | zero => simp
      | succ k =>
        have hsq : (2 * (k + 1)) * (2 * (k + 1)) = 4 * ((k + 1) * (k + 1)) := by
          calc (2 * (k + 1)) * (2 * (k + 1))
              = (2 * 2) * ((k + 1) * (k + 1)) := by ac_rfl
            _ = 4 * ((k + 1) * (k + 1)) := rfl
        rw [hsq]
        have : k + 1 ≤ (k + 1) * (k + 1) := by
          calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    have htb := tail_step4_bound (q := q) (A := (2 * m) * (2 * m)) (m := m) (by omega) h4m_le
    have hmid : 4 * m * m = (2 * m) * (2 * m) := by
      calc 4 * m * m = (2 * 2) * (m * m) := by rw [Nat.mul_assoc]
        _ = (2 * m) * (2 * m) := by ac_rfl
    rw [hsplit1, hsym_left, hsym_right, hmid]
    have hcomb : (q ^ 4 - 1) * sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m ≤
        q ^ ((2 * m) * (2 * m)) :=
      Nat.le_trans (Nat.mul_le_mul_left _ htail_le) htb
    have hq4_sub : q ^ 4 - 1 + 2 = q ^ 4 + 1 := by
      have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
      omega
    calc (q ^ 4 - 1) * (sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m +
            q ^ ((2 * m) * (2 * m)) +
            sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m)
        = (q ^ 4 - 1) * q ^ ((2 * m) * (2 * m)) +
            2 * ((q ^ 4 - 1) * sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + (t + 1)))) m) := by
            simp only [Nat.mul_add]; omega
      _ ≤ (q ^ 4 - 1) * q ^ ((2 * m) * (2 * m)) + 2 * q ^ ((2 * m) * (2 * m)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcomb) _
      _ = ((q ^ 4 - 1) + 2) * q ^ ((2 * m) * (2 * m)) := by rw [← Nat.add_mul]
      _ = q ^ ((2 * m) * (2 * m)) * (q ^ 4 + 1) := by rw [hq4_sub, Nat.mul_comm]
  have hpos_q2m1 : 0 < q ^ 2 - 1 := by omega
  have hfac : (q ^ 2 - 1) * (q ^ 2 + 1) = q ^ 4 - 1 := by
    have h2 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
    have hle : q ^ 2 ≤ q ^ 4 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h1 : (q ^ 2 - 1) * (q ^ 2 + 1) + 1 = q ^ 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      rw [← h2]
      omega
    omega
  have hcomb : (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
      sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b k) (2 * m + 1)) ≤
      (q ^ 2 - 1) * (q ^ ((2 * m) * (2 * m)) * (q ^ 4 + 1)) := by
    calc (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
            sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b k) (2 * m + 1))
        = ((q ^ 2 - 1) * (q ^ 2 + 1)) *
            ((q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b k) (2 * m + 1)) := by ac_rfl
      _ ≤ ((q ^ 2 - 1) * (q ^ 2 + 1)) *
            ((q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (2 * m - k))) (2 * m + 1)) :=
            Nat.mul_le_mul_left _ hstep1
      _ = (q ^ 2 - 1) * ((q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (2 * m - k))) (2 * m + 1)) := by
            rw [hfac]; ac_rfl
      _ ≤ (q ^ 2 - 1) * (q ^ ((2 * m) * (2 * m)) * (q ^ 4 + 1)) :=
            Nat.mul_le_mul_left _ hgauss
  exact Nat.le_of_mul_le_mul_left hcomb hpos_q2m1

/-- Even-sum bound for `n = 2m + 1` (all `m ≥ 0`, `q ≥ 2`), simplified form:
`(q^2 - 2) * (q^2 + 1) * E_{2m+1}(q) ≤ 2 * q^((2m+1)^2 + 3)`. -/
theorem even_sum_odd_bound (m q : Nat) (hq : 2 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ 2 * m + 1 →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (2 * m + 1 - k + 1) k) :
    (q ^ 2 - 2) * (q ^ 2 + 1) *
      sumRange (fun k => q ^ (2 * k * (2 * m + 1 - k)) * b k) (2 * m + 2) ≤
      2 * q ^ ((2 * m + 1) * (2 * m + 1) + 3) := by
  have hq2_eq : q ^ 2 = q * q := by simp [Nat.pow_succ]
  have hq2_ge4 : 4 ≤ q ^ 2 := by rw [hq2_eq]; exact Nat.mul_le_mul hq hq
  let n := 2 * m + 1
  let A := n * n - 1
  have hA_eq : A + 1 = n * n := by
    have : 1 ≤ n * n := by
      calc 1 = 1 * 1 := rfl
        _ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hstep1 : (q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k)) * b k) (n + 1) ≤
      (q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k))) (n + 1) := by
    rw [sumRange_mul_left, sumRange_mul_left]
    refine sumRange_le (fun k hk => ?_)
    have hkle : k ≤ n := by omega
    have hqb := qbin_upper_bound (x := q * q) (n := n) (k := k) (b := b k)
      (by omega) hkle (hb k hkle)
    rw [← hq2_eq] at hqb
    have hpow_eq : (q ^ 2) ^ (k * (n - k)) = q ^ (2 * k * (n - k)) := by
      rw [← Nat.pow_mul]; congr 1; exact (Nat.mul_assoc 2 k (n - k)).symm
    rw [hpow_eq] at hqb
    have hmul := Nat.mul_le_mul_left (q ^ (2 * k * (n - k))) hqb
    have h4eq : 2 * k * (n - k) + 2 * k * (n - k) = 4 * k * (n - k) := by
      have : 2 * (2 * k * (n - k)) = 4 * k * (n - k) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    calc (q ^ 2 - 2) * (q ^ (2 * k * (n - k)) * b k)
        = q ^ (2 * k * (n - k)) * ((q ^ 2 - 2) * b k) := by ac_rfl
      _ ≤ q ^ (2 * k * (n - k)) * ((q ^ 2 - 1) * q ^ (2 * k * (n - k))) := hmul
      _ = (q ^ 2 - 1) * (q ^ (2 * k * (n - k)) * q ^ (2 * k * (n - k))) := by ac_rfl
      _ = (q ^ 2 - 1) * q ^ (4 * k * (n - k)) := by rw [← Nat.pow_add, h4eq]
  have hgauss : (q ^ 8 - 1) * sumRange (fun k => q ^ (4 * k * (n - k))) (n + 1) ≤
      2 * q ^ (A + 8) := by
    have hsplit : sumRange (fun k => q ^ (4 * k * (n - k))) (n + 1) =
        sumRange (fun k => q ^ (4 * k * (n - k))) (m + 1) +
        sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)))) (m + 1) := by
      have ha : n + 1 = (m + 1) + (m + 1) := by omega
      rw [ha, sumRange_split]
    have hsym_l : sumRange (fun k => q ^ (4 * k * (n - k))) (m + 1) =
        sumRange (fun t => q ^ (4 * (m - t) * (m + 1 + t))) (m + 1) := by
      rw [sumRange_rev]
      refine sumRange_congr (fun t _ => ?_)
      congr 1
      have h1 : m + 1 - 1 - t = m - t := by omega
      have h2 : n - (m - t) = m + 1 + t := by omega
      rw [h1, h2]
    have hsym_r : sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)))) (m + 1) =
        sumRange (fun t => q ^ (4 * (m - t) * (m + 1 + t))) (m + 1) := by
      refine sumRange_congr (fun t _ => ?_)
      congr 1
      have h1 : n - (m + 1 + t) = m - t := by omega
      rw [h1, Nat.mul_assoc, Nat.mul_comm (m + 1 + t) (m - t), ← Nat.mul_assoc]
    have hhalf_front : sumRange (fun t => q ^ (4 * (m - t) * (m + 1 + t))) (m + 1) =
        q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m := by
      rw [sumRange_succ_front]
      have h0 : 4 * (m - 0) * (m + 1 + 0) = A := by
        have hid := exp_odd_id m 0 (by omega)
        simp at hid; exact hid
      rw [h0]
    have htail_le : sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m ≤
        sumRange (fun t => q ^ (A - 8 * (t + 1))) m := by
      refine sumRange_le (fun t ht => ?_)
      apply Nat.pow_le_pow_right (by omega)
      have hid := exp_odd_id m (t + 1) (by omega)
      have hineq := tail_odd_ineq (t + 1) (by omega)
      change 4 * (m - (t + 1)) * (m + 1 + (t + 1)) ≤ A - 8 * (t + 1)
      have hA_def : A = (2 * m + 1) * (2 * m + 1) - 1 := rfl
      rw [hA_def]
      omega
    have h8m_le : 8 * m ≤ A := by
      have hA_val : A = 4 * (m * m + m) := by
        have h : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
          omega
        change (2 * m + 1) * (2 * m + 1) - 1 = 4 * (m * m + m)
        omega
      rw [hA_val]
      cases m with
      | zero => simp
      | succ k =>
        have : 2 * (k + 1) ≤ (k + 1) * (k + 1) + (k + 1) := by
          have : k + 1 ≤ (k + 1) * (k + 1) := by
            calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
    have htb := tail_step8_bound (q := q) (A := A) (m := m) (by omega) h8m_le
    rw [hsplit, hsym_l, hsym_r, hhalf_front]
    have hq8_ge1 : 1 ≤ q ^ 8 := Nat.one_le_pow 8 q (by omega)
    have hcomb_half : (q ^ 8 - 1) *
        (q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m) ≤
        q ^ (A + 8) := by
      calc (q ^ 8 - 1) * (q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m)
          = (q ^ 8 - 1) * q ^ A +
              (q ^ 8 - 1) * sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m :=
              Nat.mul_add _ _ _
        _ ≤ (q ^ 8 - 1) * q ^ A + q ^ A :=
              Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ htail_le) htb) _
        _ = q ^ 8 * q ^ A := sub_one_mul_add hq8_ge1 (q ^ A)
        _ = q ^ (A + 8) := by rw [← Nat.pow_add, Nat.add_comm]
    calc (q ^ 8 - 1) *
            ((q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m) +
             (q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m))
        = 2 * ((q ^ 8 - 1) *
            (q ^ A + sumRange (fun t => q ^ (4 * (m - (t + 1)) * (m + 1 + (t + 1)))) m)) := by
            rw [Nat.mul_add]; omega
      _ ≤ 2 * q ^ (A + 8) := Nat.mul_le_mul_left 2 hcomb_half
  have hfac8 : (q ^ 2 - 1) * (q ^ 2 + 1) * (q ^ 4 + 1) = q ^ 8 - 1 := by
    have h1 : (q ^ 2 - 1) * (q ^ 2 + 1) = q ^ 4 - 1 := by
      have h2 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
      have hle : q ^ 2 ≤ q ^ 4 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (by omega)
      have : (q ^ 2 - 1) * (q ^ 2 + 1) + 1 = q ^ 4 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul, ← h2]; omega
      omega
    rw [h1]
    have h2 : q ^ 8 = q ^ 4 * q ^ 4 := by rw [← Nat.pow_add]
    have hle4 : q ^ 4 ≤ q ^ 8 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (by have := Nat.pow_pos (a := q) (n := 4) (by omega); omega)
    have : (q ^ 4 - 1) * (q ^ 4 + 1) + 1 = q ^ 8 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul, ← h2]
      have hpos4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
      omega
    omega
  have hcomb : (q ^ 2 - 1) * (q ^ 4 + 1) *
      ((q ^ 2 - 2) * (q ^ 2 + 1) *
        sumRange (fun k => q ^ (2 * k * (n - k)) * b k) (n + 1)) ≤
      (q ^ 2 - 1) * (q ^ 4 + 1) * (2 * q ^ (n * n + 3)) := by
    have hq4_le : q ^ (A + 8) ≤ (q ^ 4 + 1) * q ^ (n * n + 3) := by
      have h1 : A + 8 = 4 + (n * n + 3) := by omega
      rw [h1, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
    calc (q ^ 2 - 1) * (q ^ 4 + 1) *
            ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (n - k)) * b k) (n + 1))
        = (q ^ 2 - 1) * (q ^ 2 + 1) * (q ^ 4 + 1) *
            ((q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k)) * b k) (n + 1)) := by ac_rfl
      _ ≤ (q ^ 2 - 1) * (q ^ 2 + 1) * (q ^ 4 + 1) *
            ((q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k))) (n + 1)) :=
            Nat.mul_le_mul_left _ hstep1
      _ = (q ^ 2 - 1) * ((q ^ 8 - 1) * sumRange (fun k => q ^ (4 * k * (n - k))) (n + 1)) := by
            rw [hfac8]; ac_rfl
      _ ≤ (q ^ 2 - 1) * (2 * q ^ (A + 8)) := Nat.mul_le_mul_left _ hgauss
      _ ≤ (q ^ 2 - 1) * (2 * ((q ^ 4 + 1) * q ^ (n * n + 3))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hq4_le)
      _ = (q ^ 2 - 1) * (q ^ 4 + 1) * (2 * q ^ (n * n + 3)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by omega) (by omega))

/-- Disconnected-center corollary: `SO^{±}(4l, F_q)` for all `l ≥ 1`, `q ≥ 3`
satisfies `E_{2l}(q) < q^(4l^2 - 1) * (q + 1) < q^(4l^2 - 2l) * (q + 1)^(2l)`. -/
theorem so_4l_bound_all_ge1 (l q : Nat) (hl : 1 ≤ l) (hq : 3 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ 2 * l →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (2 * l - k + 1) k) :
    sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) <
      q ^ ((2 * l) * (2 * l) - 2 * l) * (q + 1) ^ (2 * l) := by
  have hev := even_sum_even_bound l q (by omega) b hb
  have hc := c_even_lt_one_plus_inv_q q hq
  have hden_pos : 0 < q * (q ^ 2 - 2) * (q ^ 2 + 1) := by
    have : 9 ≤ q ^ 2 := by
      have : 9 ≤ q * q := Nat.mul_le_mul hq hq
      simpa [Nat.pow_succ] using this
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hpow_pos : 0 < q ^ ((2 * l) * (2 * l) - 1) := Nat.pow_pos (by omega)
  have h4l2_eq : (2 * l) * (2 * l) = ((2 * l) * (2 * l) - 1) + 1 := by
    have h2l : 2 ≤ 2 * l := by omega
    have : 4 ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h2l h2l
    omega
  have hlt_sharp : sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) <
      q ^ ((2 * l) * (2 * l) - 1) * (q + 1) := by
    have hmul1 : q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
        sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)) ≤
        q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q := by
      have hp_eq : q ^ ((2 * l) * (2 * l)) = q ^ ((2 * l) * (2 * l) - 1) * q := by
        have hstep : q ^ ((2 * l) * (2 * l) - 1 + 1) = q ^ ((2 * l) * (2 * l) - 1) * q := Nat.pow_succ q _
        rw [← h4l2_eq] at hstep
        exact hstep
      calc q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1))
          ≤ q * (q ^ ((2 * l) * (2 * l)) * (q ^ 4 + 1)) := Nat.mul_le_mul_left q hev
        _ = q * ((q ^ ((2 * l) * (2 * l) - 1) * q) * (q ^ 4 + 1)) := by rw [hp_eq]
        _ = q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q := by ac_rfl
    have hmul2 : q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q <
        q ^ ((2 * l) * (2 * l) - 1) * ((q + 1) * (q ^ 2 - 2) * (q ^ 2 + 1)) * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hc hpow_pos) (by omega)
    have hcomb := Nat.lt_of_le_of_lt hmul1 hmul2
    have hcomb' : (q * (q ^ 2 - 2) * (q ^ 2 + 1)) *
        sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) <
        (q * (q ^ 2 - 2) * (q ^ 2 + 1)) * (q ^ ((2 * l) * (2 * l) - 1) * (q + 1)) := by
      calc (q * (q ^ 2 - 2) * (q ^ 2 + 1)) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)
          = q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)) := by ac_rfl
        _ < q ^ ((2 * l) * (2 * l) - 1) * ((q + 1) * (q ^ 2 - 2) * (q ^ 2 + 1)) * q := hcomb
        _ = (q * (q ^ 2 - 2) * (q ^ 2 + 1)) * (q ^ ((2 * l) * (2 * l) - 1) * (q + 1)) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hcomb'
  have hexp : q ^ ((2 * l) * (2 * l) - 1) * (q + 1) ≤
      q ^ ((2 * l) * (2 * l) - 2 * l) * (q + 1) ^ (2 * l) := by
    have h1 : (2 * l) * (2 * l) - 1 = ((2 * l) * (2 * l) - 2 * l) + (2 * l - 1) := by
      have : 2 * l ≤ (2 * l) * (2 * l) := by
        calc 2 * l = (2 * l) * 1 := (Nat.mul_one _).symm
          _ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : 2 * l = (2 * l - 1) + 1 := by omega
    have hqp : q ^ (2 * l - 1) ≤ (q + 1) ^ (2 * l - 1) := Nat.pow_le_pow_left (by omega) _
    calc q ^ ((2 * l) * (2 * l) - 1) * (q + 1)
        = q ^ ((2 * l) * (2 * l) - 2 * l) * q ^ (2 * l - 1) * (q + 1) := by
            rw [h1, Nat.pow_add]
      _ ≤ q ^ ((2 * l) * (2 * l) - 2 * l) * (q + 1) ^ (2 * l - 1) * (q + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqp)
      _ = q ^ ((2 * l) * (2 * l) - 2 * l) * ((q + 1) ^ (2 * l - 1) * (q + 1)) := by
            rw [Nat.mul_assoc]
      _ = q ^ ((2 * l) * (2 * l) - 2 * l) * (q + 1) ^ (2 * l) := by
            rw [← Nat.pow_succ]
            congr 2; omega
  exact Nat.lt_of_lt_of_le hlt_sharp hexp

/-- Unconditional `GO^{±,o}(2n, F_q)` Lemma 6.1 RHS upper bound for ALL `n ≥ 2` and ALL `q ≥ 2`
(both parities of `n` unified):
`(q - 1) * (E_n(q) + q^(n-1) * (q^n + 1) * E_{n-1}(q)) < q^(n^2 - 1) * (q + 1)^2`. -/
theorem go_rhs_bound_all_ge2 (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) (b1 b2 : Nat → Nat)
    (hb1 : ∀ k, k ≤ n →
      b1 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k)
    (hb2 : ∀ k, k ≤ n - 1 →
      b2 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - 1 - k + 1) k) :
    (q - 1) * (sumRange (fun k => q ^ (2 * k * (n - k)) * b1 k) (n + 1) +
      q ^ (n - 1) * (q ^ n + 1) *
        sumRange (fun k => q ^ (2 * k * (n - 1 - k)) * b2 k) n) <
      q ^ (n * n - 1) * (q + 1) ^ 2 := by
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  have hq2_pos : 0 < q ^ 2 - 2 := by omega
  have hqp1_pos : 0 < q ^ 2 + 1 := by omega
  have hden_pos : 0 < (q ^ 2 - 2) * (q ^ 2 + 1) := Nat.mul_pos hq2_pos hqp1_pos
  let E_n := sumRange (fun k => q ^ (2 * k * (n - k)) * b1 k) (n + 1)
  let E_n1 := sumRange (fun k => q ^ (2 * k * (n - 1 - k)) * b2 k) n
  -- Unified bound on E_n and E_{n-1}:
  --   E_{even} * D ≤ q^(k^2) * (q^4 + 1)
  --   E_{odd}  * D ≤ q^(k^2) * (2 * q^3)
  -- Hence for both parities of n:
  --   (E_n + q^(n-1)*(q^n+1)*E_{n-1}) * D * q^2 ≤ q^(n^2) * (q^2 + 1) * (q^4 + 2*q^3 + 1)
  have hqnp1_le : q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 2 ≤
      q ^ (n * n) * (q ^ 2 + 1) := by
    have hexp_n : (n - 1) + (n - 1) * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
    have hexp_n2 : (n - 1) + (n - 1) * (n - 1) + 2 ≤ n * n := by omega
    calc q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 2
        = q ^ ((n - 1) + (n - 1) * (n - 1) + n) * q ^ 2 +
            q ^ ((n - 1) + (n - 1) * (n - 1) + 2) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one]
            simp only [← Nat.pow_add]
            congr 1 <;> congr 1 <;> omega
      _ ≤ q ^ (n * n) * q ^ 2 + q ^ (n * n) := by
            rw [hexp_n]
            exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hexp_n2) _
      _ = q ^ (n * n) * (q ^ 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
  let D := (q ^ 2 - 2) * (q ^ 2 + 1)
  have hsum_bound : D * q ^ 2 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1) ≤
      q ^ (n * n) * (q ^ 2 + 1) * (q ^ 4 + 2 * q ^ 3 + 1) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    cases hpar with
    | inl hev_n =>
      let m := n / 2
      have hm_eq : n = 2 * m := by omega
      have hEn : D * E_n ≤ q ^ (n * n) * (q ^ 4 + 1) := by
        have h := even_sum_even_bound m q hq b1 (fun k hk => by rw [← hm_eq]; exact hb1 k (by omega))
        have hE_eq : sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b1 k) (2 * m + 1) = E_n := by
          simp only [E_n, hm_eq]
        rw [hE_eq, ← hm_eq] at h
        exact h
      have hEn1 : D * E_n1 ≤ q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3) := by
        have hm1 : n - 1 = 2 * (m - 1) + 1 := by omega
        have h := even_sum_odd_bound (m - 1) q hq b2 (fun k hk => by rw [← hm1]; exact hb2 k (by omega))
        have hE1_eq : sumRange (fun k => q ^ (2 * k * (2 * (m - 1) + 1 - k)) * b2 k)
            (2 * (m - 1) + 2) = E_n1 := by
          simp only [E_n1, hm1]
          congr 1; omega
        rw [hE1_eq, ← hm1] at h
        calc D * E_n1 ≤ 2 * q ^ ((n - 1) * (n - 1) + 3) := h
          _ = q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3) := by rw [Nat.pow_add]; ac_rfl
      have hq2_le : q ^ 2 ≤ q ^ 2 + 1 := by omega
      calc D * q ^ 2 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)
          = q ^ 2 * (D * E_n) + q ^ (n - 1) * (q ^ n + 1) * q ^ 2 * (D * E_n1) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ q ^ 2 * (q ^ (n * n) * (q ^ 4 + 1)) +
              q ^ (n - 1) * (q ^ n + 1) * q ^ 2 * (q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hEn) (Nat.mul_le_mul_left _ hEn1)
        _ ≤ (q ^ 2 + 1) * (q ^ (n * n) * (q ^ 4 + 1)) +
              (q ^ (n * n) * (q ^ 2 + 1)) * (2 * q ^ 3) :=
              Nat.add_le_add
                (Nat.mul_le_mul_right _ hq2_le)
                (by
                  have hrearr : q ^ (n - 1) * (q ^ n + 1) * q ^ 2 *
                      (q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3)) =
                      (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 2) * (2 * q ^ 3) := by ac_rfl
                  rw [hrearr]
                  exact Nat.mul_le_mul_right _ hqnp1_le)
        _ = (q ^ (n * n) * (q ^ 2 + 1)) * (q ^ 4 + 1) +
              (q ^ (n * n) * (q ^ 2 + 1)) * (2 * q ^ 3) := by ac_rfl
        _ = q ^ (n * n) * (q ^ 2 + 1) * ((q ^ 4 + 1) + 2 * q ^ 3) := (Nat.mul_add _ _ _).symm
        _ = q ^ (n * n) * (q ^ 2 + 1) * (q ^ 4 + 2 * q ^ 3 + 1) := by congr 1; omega
    | inr hodd_n =>
      let m := n / 2
      have hm_eq : n = 2 * m + 1 := by omega
      have hEn : D * E_n ≤ q ^ (n * n) * (2 * q ^ 3) := by
        have h := even_sum_odd_bound m q hq b1 (fun k hk => by rw [← hm_eq]; exact hb1 k (by omega))
        have hE_eq : sumRange (fun k => q ^ (2 * k * (2 * m + 1 - k)) * b1 k) (2 * m + 2) = E_n := by
          simp only [E_n, hm_eq]
        rw [hE_eq, ← hm_eq] at h
        calc D * E_n ≤ 2 * q ^ (n * n + 3) := h
          _ = q ^ (n * n) * (2 * q ^ 3) := by rw [Nat.pow_add]; ac_rfl
      have hEn1 : D * E_n1 ≤ q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1) := by
        have hm1 : n - 1 = 2 * m := by omega
        have h := even_sum_even_bound m q hq b2 (fun k hk => by rw [← hm1]; exact hb2 k (by omega))
        have hE1_eq : sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b2 k) (2 * m + 1) = E_n1 := by
          simp only [E_n1, hm1]
          congr 1; omega
        rw [hE1_eq, ← hm1] at h
        exact h
      have hq2_le : q ^ 2 ≤ q ^ 2 + 1 := by omega
      calc D * q ^ 2 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)
          = q ^ 2 * (D * E_n) + q ^ (n - 1) * (q ^ n + 1) * q ^ 2 * (D * E_n1) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ q ^ 2 * (q ^ (n * n) * (2 * q ^ 3)) +
              q ^ (n - 1) * (q ^ n + 1) * q ^ 2 * (q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hEn) (Nat.mul_le_mul_left _ hEn1)
        _ ≤ (q ^ 2 + 1) * (q ^ (n * n) * (2 * q ^ 3)) +
              (q ^ (n * n) * (q ^ 2 + 1)) * (q ^ 4 + 1) :=
              Nat.add_le_add
                (Nat.mul_le_mul_right _ hq2_le)
                (by
                  have hrearr : q ^ (n - 1) * (q ^ n + 1) * q ^ 2 *
                      (q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1)) =
                      (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 2) * (q ^ 4 + 1) := by ac_rfl
                  rw [hrearr]
                  exact Nat.mul_le_mul_right _ hqnp1_le)
        _ = (q ^ (n * n) * (q ^ 2 + 1)) * (2 * q ^ 3) +
              (q ^ (n * n) * (q ^ 2 + 1)) * (q ^ 4 + 1) := by ac_rfl
        _ = q ^ (n * n) * (q ^ 2 + 1) * (2 * q ^ 3 + (q ^ 4 + 1)) := (Nat.mul_add _ _ _).symm
        _ = q ^ (n * n) * (q ^ 2 + 1) * (q ^ 4 + 2 * q ^ 3 + 1) := by congr 1; omega
  -- Factor `q^4 + 2*q^3 + 1 = (q + 1) * (q^3 + q^2 - q + 1)` and apply `c_go_lt_target`.
  have hfac_go : (q + 1) * (q ^ 3 + q ^ 2 + 1) = q ^ 4 + 2 * q ^ 3 + 1 + (q ^ 2 + q) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul,
      Nat.add_mul, Nat.one_mul]
    have hq4 : q * q ^ 3 = q ^ 4 := by
      calc q * q ^ 3 = q ^ 3 * q := Nat.mul_comm _ _
        _ = q ^ 4 := (Nat.pow_succ q 3).symm
    have hq3 : q * q ^ 2 = q ^ 3 := by
      calc q * q ^ 2 = q ^ 2 * q := Nat.mul_comm _ _
        _ = q ^ 3 := (Nat.pow_succ q 2).symm
    rw [hq4, hq3]; omega
  have hgo_ineq : (q - 1) * (q ^ 4 + 2 * q ^ 3 + 1) < q * (q + 1) ^ 2 * (q ^ 2 - 2) := by
    have hc := c_go_lt_target q hq
    have hmul_id : (q - 1) * (q + 1) * (q ^ 3 + q ^ 2 + 1) =
        (q - 1) * (q ^ 4 + 2 * q ^ 3 + 1) + (q - 1) * (q + 1) * q := by
      rw [Nat.mul_assoc, hfac_go, Nat.mul_add]
      congr 1
      have : q ^ 2 + q = (q + 1) * q := by rw [Nat.add_mul, Nat.one_mul]; simp [Nat.pow_succ]
      rw [this]; ac_rfl
    omega
  -- Multiply by `q^(n^2 - 1) * (q^2 + 1)` and cancel `D * q^2`.
  have hnn1 : n * n = (n * n - 1) + 1 := by
    have : 4 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  have hstep_final : (D * q ^ 2) * ((q - 1) * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)) <
      (D * q ^ 2) * (q ^ (n * n - 1) * (q + 1) ^ 2) := by
    have hpos_fac : 0 < q ^ (n * n - 1) * q * (q ^ 2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) hqp1_pos
    calc (D * q ^ 2) * ((q - 1) * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1))
        = (q - 1) * (D * q ^ 2 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)) := by ac_rfl
      _ ≤ (q - 1) * (q ^ (n * n) * (q ^ 2 + 1) * (q ^ 4 + 2 * q ^ 3 + 1)) :=
            Nat.mul_le_mul_left _ hsum_bound
      _ = (q ^ (n * n - 1) * q * (q ^ 2 + 1)) * ((q - 1) * (q ^ 4 + 2 * q ^ 3 + 1)) := by
            have hp_nn : q ^ (n * n) = q ^ (n * n - 1) * q := by
              have hstep : q ^ (n * n - 1 + 1) = q ^ (n * n - 1) * q := Nat.pow_succ q _
              rw [← hnn1] at hstep
              exact hstep
            rw [hp_nn]; ac_rfl
      _ < (q ^ (n * n - 1) * q * (q ^ 2 + 1)) * (q * (q + 1) ^ 2 * (q ^ 2 - 2)) :=
            Nat.mul_lt_mul_of_pos_left hgo_ineq hpos_fac
      _ = (D * q ^ 2) * (q ^ (n * n - 1) * (q + 1) ^ 2) := by
            simp only [D, show q ^ 2 = q * q by simp [Nat.pow_succ]]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hstep_final

/-- Conjectured upper bound for `GO^{±,o}(2n, F_q)` for ALL `n ≥ 2` and ALL `q ≥ 2`. -/
theorem go_conj_bound_all_ge2 (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) (b1 b2 : Nat → Nat)
    (hb1 : ∀ k, k ≤ n →
      b1 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k)
    (hb2 : ∀ k, k ≤ n - 1 →
      b2 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - 1 - k + 1) k) :
    (q - 1) * (sumRange (fun k => q ^ (2 * k * (n - k)) * b1 k) (n + 1) +
      q ^ (n - 1) * (q ^ n + 1) *
        sumRange (fun k => q ^ (2 * k * (n - 1 - k)) * b2 k) n) <
      q ^ (n * n - n) * (q + 1) ^ (n + 1) :=
  Nat.lt_of_lt_of_le (go_rhs_bound_all_ge2 n q hn hq b1 b2 hb1 hb2)
    (go_sharp_le_conj n q (by omega) hq)

/-- Exact exponent identities for `O_n(q)` centered at `k = m` (`n = 2m`) and `k = m+1` (`n = 2m+1`). -/
theorem exp_so_even_plus (m t : Nat) (ht : t ≤ m) :
    4 * (m + t) * (m - t) + 2 * (m + t) + (4 * t * t - 2 * t) =
      (2 * m) * (2 * m) + 2 * m := by
  have hev := exp_even_id m t ht
  have hcomm : 4 * (m + t) * (m - t) = 4 * (m - t) * (m + t) := by
    rw [Nat.mul_assoc, Nat.mul_comm (m + t) (m - t), ← Nat.mul_assoc]
  have h2t_le : 2 * t ≤ 4 * t * t := by
    cases t with
    | zero => simp
    | succ s =>
      have : 1 ≤ s + 1 := by omega
      have h1 : 4 * (s + 1) ≤ 4 * (s + 1) * (s + 1) := tail_even_ineq (s + 1) this
      omega
  omega

theorem exp_so_even_minus (m t : Nat) (ht : t ≤ m) :
    4 * (m - t) * (m + t) + 2 * (m - t) + (4 * t * t + 2 * t) =
      (2 * m) * (2 * m) + 2 * m := by
  have hev := exp_even_id m t ht
  have h2tm : 2 * (m - t) + 2 * t = 2 * m := by omega
  omega

theorem exp_so_odd_minus (m t : Nat) (ht : t ≤ m + 1) :
    4 * (m + 1 - t) * (m + t) + 2 * (m + 1 - t) + (4 * t * t - 2 * t) =
      (2 * m + 1) * (2 * m + 1) + (2 * m + 1) := by
  have h2t_le : 2 * t ≤ 4 * t * t := by
    cases t with
    | zero => simp
    | succ s =>
      have h1 : 4 * (s + 1) ≤ 4 * (s + 1) * (s + 1) := tail_even_ineq (s + 1) (by omega)
      omega
  have halg : (m + 1 - t) * (m + t) + t * t = m * m + m + t := by
    cases t with
    | zero =>
      simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero]
      rw [Nat.add_mul, Nat.one_mul]
    | succ s =>
      have hm_s : m = (m - s) + s := by omega
      have hsub : m + 1 - (s + 1) = m - s := by omega
      rw [hsub]
      calc (m - s) * (m + (s + 1)) + (s + 1) * (s + 1)
          = (m - s) * m + (m - s) * s + (m - s) + (s * s + 2 * s + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        _ = (m - s) * m + ((m - s) + s) * s + (m - s) + s + (s + 1) := by
              rw [Nat.add_mul]; omega
        _ = (m - s) * m + m * s + m + (s + 1) := by
              rw [← hm_s]; omega
        _ = ((m - s) + s) * m + m + (s + 1) := by
              rw [Nat.mul_comm m s, ← Nat.add_mul]
        _ = m * m + m + (s + 1) := by rw [← hm_s]
  have hN : (2 * m + 1) * (2 * m + 1) + (2 * m + 1) = 4 * (m * m + m) + 2 * (m + 1) := by
    have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
      omega
    omega
  have h4 : 4 * (m + 1 - t) * (m + t) = 4 * ((m + 1 - t) * (m + t)) := Nat.mul_assoc _ _ _
  have hmul4 : 4 * ((m + 1 - t) * (m + t)) + 4 * (t * t) = 4 * (m * m + m + t) := by
    rw [← Nat.mul_add, halg]
  have h4tt : 4 * t * t = 4 * (t * t) := Nat.mul_assoc 4 t t
  omega

theorem exp_so_odd_plus (m t : Nat) (ht : t ≤ m) :
    4 * (m + 1 + t) * (m - t) + 2 * (m + 1 + t) + (4 * t * t + 2 * t) =
      (2 * m + 1) * (2 * m + 1) + (2 * m + 1) := by
  have hm : m = (m - t) + t := by omega
  have halg : (m + 1 + t) * (m - t) + t * t + t = m * m + m := by
    calc (m + 1 + t) * (m - t) + t * t + t
        = m * (m - t) + (m - t) + t * (m - t) + t * t + t := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      _ = m * (m - t) + (m - t) + ((m - t) + t) * t + t := by
            rw [Nat.mul_comm t (m - t), Nat.add_assoc (m * (m - t) + (m - t)),
              ← Nat.add_mul]
      _ = m * (m - t) + m * t + ((m - t) + t) := by
            rw [← hm]; omega
      _ = m * ((m - t) + t) + m := by
            rw [← Nat.mul_add, ← hm]
      _ = m * m + m := by rw [← hm]
  have hN : (2 * m + 1) * (2 * m + 1) + (2 * m + 1) = 4 * (m * m + m) + 2 * (m + 1) := by
    have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
      omega
    omega
  have hmul4 : 4 * ((m + 1 + t) * (m - t)) + 4 * (t * t) + 4 * t = 4 * (m * m + m) := by
    rw [← Nat.mul_add, ← Nat.mul_add, halg]
  have h4 : 4 * (m + 1 + t) * (m - t) = 4 * ((m + 1 + t) * (m - t)) := Nat.mul_assoc _ _ _
  have h4tt : 4 * t * t = 4 * (t * t) := Nat.mul_assoc 4 t t
  omega

/-- Unconditional sharper bound for `SO(2n+1, F_q)` for ALL `n ≥ 2` and ALL `q ≥ 2`:
`O_n(q) < q^(n^2 + n - 2) * (q + 1)^2`. -/
theorem odd_sum_bound_all_ge2 (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ n →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k) :
    sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1) <
      q ^ (n * n + n - 2) * (q + 1) ^ 2 := by
  have hq2_eq : q ^ 2 = q * q := by simp [Nat.pow_succ]
  have hq2_ge4 : 4 ≤ q ^ 2 := by rw [hq2_eq]; exact Nat.mul_le_mul hq hq
  -- Step 1: apply qbin_upper_bound to every term k <= n.
  have hstep1 : (q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1) ≤
      (q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) := by
    rw [sumRange_mul_left, sumRange_mul_left]
    refine sumRange_le (fun k hk => ?_)
    have hkle : k ≤ n := by omega
    have hqb := qbin_upper_bound (x := q * q) (n := n) (k := k) (b := b k)
      (by omega) hkle (hb k hkle)
    rw [← hq2_eq] at hqb
    have hpow_eq : (q ^ 2) ^ (k * (n - k)) = q ^ (2 * k * (n - k)) := by
      rw [← Nat.pow_mul]; congr 1; exact (Nat.mul_assoc 2 k (n - k)).symm
    rw [hpow_eq] at hqb
    have hmul := Nat.mul_le_mul_left (q ^ (2 * k * (n - k + 1))) hqb
    have hexp_eq : 2 * k * (n - k + 1) + 2 * k * (n - k) = 4 * k * (n - k) + 2 * k := by
      have : 2 * k * (n - k + 1) = 2 * k * (n - k) + 2 * k := by rw [Nat.mul_add, Nat.mul_one]
      have h4 : 2 * k * (n - k) + 2 * k * (n - k) = 4 * k * (n - k) := by
        have : 2 * (2 * k * (n - k)) = 4 * k * (n - k) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      omega
    calc (q ^ 2 - 2) * (q ^ (2 * k * (n - k + 1)) * b k)
        = q ^ (2 * k * (n - k + 1)) * ((q ^ 2 - 2) * b k) := by ac_rfl
      _ ≤ q ^ (2 * k * (n - k + 1)) * ((q ^ 2 - 1) * q ^ (2 * k * (n - k))) := hmul
      _ = (q ^ 2 - 1) * (q ^ (2 * k * (n - k + 1)) * q ^ (2 * k * (n - k))) := by ac_rfl
      _ = (q ^ 2 - 1) * q ^ (4 * k * (n - k) + 2 * k) := by rw [← Nat.pow_add, hexp_eq]
  -- Step 2: Gaussian sum bound for both parities of n >= 2.
  let N := n * n + n
  have hN_ge6 : 6 ≤ N := by
    have : 4 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  have hgauss_clean : (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) + q ^ N ≤
      q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := by
    have hq4_ge1 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    have hmid_comb : (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N =
        q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := by
      have h1 : (q ^ 4 - 1) * q ^ N + q ^ N = q ^ 4 * q ^ N := sub_one_mul_add hq4_ge1 (q ^ N)
      have h2 : q ^ (N - 2) * q ^ 6 = q ^ (N + 4) := by rw [← Nat.pow_add]; congr 1; omega
      have h3 : q ^ (N - 2) * q ^ 4 = q ^ (N + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : q ^ 4 * q ^ N = q ^ (N + 4) := by rw [← Nat.pow_add, Nat.add_comm]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, h2, h3]
      omega
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    cases hpar with
    | inl hev =>
      let m := n / 2
      have hm_eq : n = 2 * m := by omega
      have hm_ge1 : 1 ≤ m := by omega
      have hsplit : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) =
          sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m +
          q ^ N +
          sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m := by
        have ha : n + 1 = (m + 1) + m := by omega
        rw [ha, sumRange_split, sumRange]
        have hmid_exp : 4 * m * (n - m) + 2 * m = N := by
          have : n - m = m := by omega
          rw [this]
          simp only [N, hm_eq]
          have : 4 * m * m = (2 * m) * (2 * m) := by
            calc 4 * m * m = (2 * 2) * (m * m) := by rw [Nat.mul_assoc]
              _ = (2 * m) * (2 * m) := by ac_rfl
          rw [this]
        rw [hmid_exp]
      have hleft_le : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m ≤
          sumRange (fun t => q ^ (N - 2 - 4 * (t + 1))) m := by
        rw [sumRange_rev]
        refine sumRange_le (fun t ht => ?_)
        apply Nat.pow_le_pow_right (by omega)
        have h1 : m - 1 - t = m - (t + 1) := by omega
        have h2 : n - (m - (t + 1)) = m + (t + 1) := by omega
        rw [h1, h2]
        have hid := exp_so_even_minus m (t + 1) (by omega)
        have hin := tail_so_plus_ineq (t + 1) (by omega)
        simp only [N, hm_eq] at *
        omega
      have hright_le : sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m ≤
          sumRange (fun t => q ^ (N + 2 - 4 * (t + 1))) m := by
        refine sumRange_le (fun t ht => ?_)
        apply Nat.pow_le_pow_right (by omega)
        have h1 : m + 1 + t = m + (t + 1) := by omega
        have h2 : n - (m + (t + 1)) = m - (t + 1) := by omega
        rw [h1, h2]
        have hid := exp_so_even_plus m (t + 1) (by omega)
        have hin := tail_so_minus_ineq (t + 1) (by omega)
        simp only [N, hm_eq] at *
        omega
      have h4m_N2 : 4 * m ≤ N - 2 := by
        have hN_val : N = 4 * (m * m) + 2 * m := by
          simp only [N, hm_eq]
          have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
          rw [this]
        have hmm : m ≤ m * m := by
          calc m = m * 1 := (Nat.mul_one m).symm
            _ ≤ m * m := Nat.mul_le_mul_left m hm_ge1
        have h2m_ge2 : 2 ≤ 2 * m := by omega
        omega
      have htb_l := tail_step4_bound (q := q) (A := N - 2) (m := m) (by omega) h4m_N2
      have htb_r := tail_step4_bound (q := q) (A := N + 2) (m := m) (by omega) (by omega)
      rw [hsplit]
      calc (q ^ 4 - 1) * (sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m + q ^ N +
              sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m) + q ^ N
          = (q ^ 4 - 1) * q ^ N +
              (q ^ 4 - 1) * sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m +
              (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m + q ^ N := by
              simp only [Nat.mul_add]; omega
        _ ≤ (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N := by
              have hl := Nat.le_trans (Nat.mul_le_mul_left _ hleft_le) htb_l
              have hr := Nat.le_trans (Nat.mul_le_mul_left _ hright_le) htb_r
              omega
        _ = q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := hmid_comb
    | inr hodd =>
      let m := n / 2
      have hm_eq : n = 2 * m + 1 := by omega
      have hm_ge1 : 1 ≤ m := by omega
      have hsplit : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) =
          sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) +
          q ^ N +
          sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m := by
        have ha : n + 1 = (m + 2) + m := by omega
        rw [ha, sumRange_split, sumRange]
        have hmid_exp : 4 * (m + 1) * (n - (m + 1)) + 2 * (m + 1) = N := by
          have hid := exp_so_odd_minus m 0 (by omega)
          simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero] at hid
          have hsub : n - (m + 1) = m := by omega
          rw [hsub]
          simpa [N, hm_eq] using hid
        rw [hmid_exp]
      have hleft_le : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) ≤
          sumRange (fun t => q ^ (N + 2 - 4 * (t + 1))) (m + 1) := by
        rw [sumRange_rev]
        refine sumRange_le (fun t ht => ?_)
        apply Nat.pow_le_pow_right (by omega)
        have h1 : m + 1 - 1 - t = m + 1 - (t + 1) := by omega
        have h2 : n - (m + 1 - (t + 1)) = m + (t + 1) := by omega
        rw [h1, h2]
        have hid := exp_so_odd_minus m (t + 1) (by omega)
        have hin := tail_so_minus_ineq (t + 1) (by omega)
        simp only [N, hm_eq] at *
        omega
      have hright_le : sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m ≤
          sumRange (fun t => q ^ (N - 2 - 4 * (t + 1))) m := by
        refine sumRange_le (fun t ht => ?_)
        apply Nat.pow_le_pow_right (by omega)
        have h1 : m + 2 + t = m + 1 + (t + 1) := by omega
        have h2 : n - (m + 1 + (t + 1)) = m - (t + 1) := by omega
        rw [h1, h2]
        have hid := exp_so_odd_plus m (t + 1) (by omega)
        have hin := tail_so_plus_ineq (t + 1) (by omega)
        simp only [N, hm_eq] at *
        omega
      have h4m1_N2 : 4 * (m + 1) ≤ N + 2 := by
        have hN_val : N = 4 * (m * m + m) + 2 * (m + 1) := by
          simp only [N, hm_eq]
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
          omega
        omega
      have h4m_Nm2 : 4 * m ≤ N - 2 := by
        have hN_val : N = 4 * (m * m + m) + 2 * (m + 1) := by
          simp only [N, hm_eq]
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
          omega
        omega
      have htb_l := tail_step4_bound (q := q) (A := N + 2) (m := m + 1) (by omega) h4m1_N2
      have htb_r := tail_step4_bound (q := q) (A := N - 2) (m := m) (by omega) h4m_Nm2
      rw [hsplit]
      calc (q ^ 4 - 1) * (sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) + q ^ N +
              sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m) + q ^ N
          = (q ^ 4 - 1) * q ^ N +
              (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) +
              (q ^ 4 - 1) * sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m + q ^ N := by
              simp only [Nat.mul_add]; omega
        _ ≤ (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N := by
              have hl := Nat.le_trans (Nat.mul_le_mul_left _ hleft_le) htb_l
              have hr := Nat.le_trans (Nat.mul_le_mul_left _ hright_le) htb_r
              omega
        _ = q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := hmid_comb
  -- Step 3: combine with c_so_lt_target and cancel (q^2 - 1) * (q^2 - 2) * (q^2 + 1) * q^2.
  have hfac : (q ^ 2 - 1) * (q ^ 2 + 1) = q ^ 4 - 1 := by
    have h2 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
    have hle : q ^ 2 ≤ q ^ 4 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (by omega)
    have : (q ^ 2 - 1) * (q ^ 2 + 1) + 1 = q ^ 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul, ← h2]; omega
    omega
  have hso := c_so_lt_target q hq
  have hpos_pow : 0 < q ^ (N - 2) := Nat.pow_pos (by omega)
  have hcomb_all : (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
      sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
      (q ^ 2 - 1) * q ^ N <
      (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 2) * (q + 1) ^ 2)) +
      (q ^ 2 - 1) * q ^ N := by
    have hl : (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
        sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
        (q ^ 2 - 1) * q ^ N ≤
        (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) := by
      calc (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
              (q ^ 2 - 1) * q ^ N
          = ((q ^ 2 - 1) * (q ^ 2 + 1)) *
              ((q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
              (q ^ 2 - 1) * q ^ N := by ac_rfl
        _ ≤ ((q ^ 2 - 1) * (q ^ 2 + 1)) *
              ((q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1)) +
              (q ^ 2 - 1) * q ^ N :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep1) _
        _ = (q ^ 2 - 1) * ((q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) + q ^ N) := by
              rw [hfac, Nat.mul_add]; ac_rfl
        _ ≤ (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) :=
              Nat.mul_le_mul_left _ hgauss_clean
    have hlt : q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) <
        q ^ (N - 2) * ((q + 1) ^ 2 * (q ^ 2 - 2) * (q ^ 2 + 1) + q ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hso hpos_pow
    have hr : (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) <
        (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 2) * (q + 1) ^ 2)) +
        (q ^ 2 - 1) * q ^ N := by
      have hN_eq : q ^ (N - 2) * q ^ 2 = q ^ N := by rw [← Nat.pow_add]; congr 1; omega
      have hmul := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < q ^ 2 - 1)
      calc (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1))
          < (q ^ 2 - 1) * (q ^ (N - 2) * ((q + 1) ^ 2 * (q ^ 2 - 2) * (q ^ 2 + 1) + q ^ 2)) := hmul
        _ = (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 2) * (q + 1) ^ 2)) +
              (q ^ 2 - 1) * q ^ N := by
              rw [Nat.mul_add, Nat.mul_add, hN_eq]; ac_rfl
    exact Nat.lt_of_le_of_lt hl hr
  have hlt_cancel := Nat.lt_of_add_lt_add_right hcomb_all
  have hlt_cancel2 := Nat.lt_of_mul_lt_mul_left hlt_cancel
  exact Nat.lt_of_mul_lt_mul_left hlt_cancel2

/-- Conjectured upper bound for `SO(2n+1, F_q)` for ALL `n ≥ 1` and ALL `q ≥ 2`. -/
theorem so_conj_bound_all_ge1 (n q : Nat) (hn : 1 ≤ n) (hq : 2 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ n →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k) :
    sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1) <
      q ^ (n * n) * (q + 1) ^ n := by
  by_cases h1 : n = 1
  · subst h1
    have hb0 : b 0 = 1 := by
      have h := hb 0 (by omega)
      simp [prodPowSubOne] at h
      exact h
    have hb1 : b 1 = 1 := by
      have h := hb 1 (by omega)
      simp [prodPowSubOne] at h
      have hpos : 0 < q * q - 1 := by
        have : 4 ≤ q * q := Nat.mul_le_mul hq hq
        omega
      have : b 1 * (q * q - 1) = 1 * (q * q - 1) := by simpa using h
      exact Nat.eq_of_mul_eq_mul_right hpos this
    simp only [sumRange, hb0, hb1, Nat.mul_zero, Nat.zero_add, Nat.sub_self, Nat.mul_one,
      Nat.pow_one]
    have hsq : q ^ 2 = q * q := by simp [Nat.pow_succ]
    have hp0 : q ^ (0 * (1 - 0 + 1)) = 1 := by simp
    rw [hp0]
    have hnb := so_n1_bound q hq
    omega
  · exact Nat.lt_of_lt_of_le (odd_sum_bound_all_ge2 n q (by omega) hq b hb)
      (so_sharp_le_conj n q (by omega) hq)

/-- Exact power expansions for `v + 3` so linear-bound certificates close cleanly. -/
private theorem sq_v3 (v : Nat) : (v + 3) ^ 2 = v ^ 2 + 6 * v + 9 := by
  have h : (v + 3) * (v + 3) = v * v + 6 * v + 9 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  simpa [Nat.pow_succ, Nat.pow_zero] using h

private theorem cube_v3 (v : Nat) : (v + 3) ^ 3 = v ^ 3 + 9 * v ^ 2 + 27 * v + 27 := by
  have h1 : (v + 3) ^ 3 = (v + 3) ^ 2 * (v + 3) := Nat.pow_succ _ 2
  rw [h1, sq_v3, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h2 : v ^ 2 * v = v ^ 3 := (Nat.pow_succ v 2).symm
  have h3 : (6 * v) * v = 6 * v ^ 2 := by
    rw [Nat.mul_assoc, show v * v = v ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3]; omega

private theorem pow4_v3 (v : Nat) :
    (v + 3) ^ 4 = v ^ 4 + 12 * v ^ 3 + 54 * v ^ 2 + 108 * v + 81 := by
  have h1 : (v + 3) ^ 4 = (v + 3) ^ 3 * (v + 3) := Nat.pow_succ _ 3
  rw [h1, cube_v3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : v ^ 3 * v = v ^ 4 := (Nat.pow_succ v 3).symm
  have h3 : (9 * v ^ 2) * v = 9 * v ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 2]
  have h4 : (27 * v) * v = 27 * v ^ 2 := by
    rw [Nat.mul_assoc, show v * v = v ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4]; omega

private theorem pow5_v3 (v : Nat) :
    (v + 3) ^ 5 = v ^ 5 + 15 * v ^ 4 + 90 * v ^ 3 + 270 * v ^ 2 + 405 * v + 243 := by
  have h1 : (v + 3) ^ 5 = (v + 3) ^ 4 * (v + 3) := Nat.pow_succ _ 4
  rw [h1, pow4_v3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : v ^ 4 * v = v ^ 5 := (Nat.pow_succ v 4).symm
  have h3 : (12 * v ^ 3) * v = 12 * v ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 3]
  have h4 : (54 * v ^ 2) * v = 54 * v ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 2]
  have h5 : (108 * v) * v = 108 * v ^ 2 := by
    rw [Nat.mul_assoc, show v * v = v ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4, h5]; omega

private theorem pow6_v3 (v : Nat) :
    (v + 3) ^ 6 = v ^ 6 + 18 * v ^ 5 + 135 * v ^ 4 + 540 * v ^ 3 + 1215 * v ^ 2 + 1458 * v + 729 := by
  have h1 : (v + 3) ^ 6 = (v + 3) ^ 5 * (v + 3) := Nat.pow_succ _ 5
  rw [h1, pow5_v3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : v ^ 5 * v = v ^ 6 := (Nat.pow_succ v 5).symm
  have h3 : (15 * v ^ 4) * v = 15 * v ^ 5 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 4]
  have h4 : (90 * v ^ 3) * v = 90 * v ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 3]
  have h5 : (270 * v ^ 2) * v = 270 * v ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ v 2]
  have h6 : (405 * v) * v = 405 * v ^ 2 := by
    rw [Nat.mul_assoc, show v * v = v ^ 2 by simp [Nat.pow_succ]]
  rw [h2, h3, h4, h5, h6]; omega

/-- Linear-bound polynomial positivity for `C_even(q) < 1 + 1/q` (`q ≥ 3`) in `v = q - 3`:
`q^4 - q^3 - q^2 - 3q - 2 = v^4 + 11v^3 + 44v^2 + 72v + 34 > 0`. -/
theorem even_v3_poly_eq (v : Nat) :
    (v + 3) ^ 3 + (v + 3) ^ 2 + 3 * (v + 3) + 2 +
      (v ^ 4 + 11 * v ^ 3 + 44 * v ^ 2 + 72 * v + 34) = (v + 3) ^ 4 := by
  rw [pow4_v3, cube_v3, sq_v3]; omega

/-- Linear-bound polynomial positivity for `C_SO(q) < 1 + 1/q` (`q ≥ 3`) in `v = q - 3`:
`q^5 - 2q^4 - q^3 - q^2 - 2q - 1 = v^5 + 13v^4 + 65v^3 + 152v^2 + 154v + 38 > 0`. -/
theorem so_lin_poly_pos (q : Nat) (hq : 3 ≤ q) :
    2 * q ^ 4 + q ^ 3 + q ^ 2 + 2 * q + 1 < q ^ 5 := by
  obtain ⟨v, rfl⟩ := (⟨q - 3, by omega⟩ : ∃ v, q = v + 3)
  rw [pow5_v3, pow4_v3, cube_v3, sq_v3]; omega

/-- Cleared-denominator inequality `C_SO(q) < 1 + 1/q` for all `q ≥ 3`. -/
theorem c_so_lt_one_plus_inv_q (q : Nat) (hq : 3 ≤ q) :
    q ^ 6 + q ^ 4 + 1 < (q + 1) * q * (q ^ 2 - 2) * (q ^ 2 + 1) + q ^ 2 := by
  have hpos := so_lin_poly_pos q hq
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have : 9 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  have hq3 : q ^ 3 = q * q ^ 2 := by
    calc q ^ 3 = q ^ 2 * q := Nat.pow_succ q 2
      _ = q * q ^ 2 := Nat.mul_comm _ _
  have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
  have hq5 : q ^ 5 = q * q ^ 4 := by
    calc q ^ 5 = q ^ 4 * q := Nat.pow_succ q 4
      _ = q * q ^ 4 := Nat.mul_comm _ _
  have hq6 : q ^ 6 = q * q ^ 5 := by
    calc q ^ 6 = q ^ 5 * q := Nat.pow_succ q 5
      _ = q * q ^ 5 := Nat.mul_comm _ _
  have hp : (q ^ 2 - 2) * (q ^ 2 + 1) = q ^ 4 - (q ^ 2 + 2) := by
    have : (q ^ 2 - 2) * (q ^ 2 + 1) + (q ^ 2 + 2) = q ^ 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, ← hq4]
      have : 2 * q ^ 2 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hsub_le : q ^ 2 + 2 ≤ q ^ 4 := by
    have : 9 * q ^ 2 ≤ q ^ 4 := by rw [hq4]; exact Nat.mul_le_mul_right _ hq2_ge9
    omega
  have hstep1 : ((q + 1) * q) * (q ^ 4 - (q ^ 2 + 2)) + ((q + 1) * q) * (q ^ 2 + 2) =
      ((q + 1) * q) * q ^ 4 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsub_le]
  have hqq1 : (q + 1) * q = q ^ 2 + q := by rw [Nat.add_mul, Nat.one_mul]; simp [Nat.pow_succ]
  have hterm1 : (q ^ 2 + q) * q ^ 4 = q ^ 6 + q ^ 5 := by
    rw [Nat.add_mul, ← hq5]
    have : q ^ 2 * q ^ 4 = q ^ 6 := by rw [← Nat.pow_add]
    rw [this]
  have hterm2 : (q ^ 2 + q) * (q ^ 2 + 2) = q ^ 4 + q ^ 3 + 2 * q ^ 2 + 2 * q := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, ← hq4, ← hq3]; omega
  rw [Nat.mul_assoc ((q + 1) * q), hp]
  rw [hqq1]
  rw [hqq1] at hstep1
  omega

/-- Linear uniform bound for `SO(2n+1, F_q)` (all `n ≥ 1`, all `q ≥ 3`):
`O_n(q) < q^(n^2 + n - 1) * (q + 1)`. -/
theorem so_lin_bound_all_ge1 (n q : Nat) (hn : 1 ≤ n) (hq : 3 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ n →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k) :
    sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1) <
      q ^ (n * n + n - 1) * (q + 1) := by
  by_cases h1 : n = 1
  · subst h1
    have hb0 : b 0 = 1 := by
      have h := hb 0 (by omega); simp [prodPowSubOne] at h; exact h
    have hb1 : b 1 = 1 := by
      have h := hb 1 (by omega); simp [prodPowSubOne] at h
      have hpos : 0 < q * q - 1 := by have : 9 ≤ q * q := Nat.mul_le_mul hq hq; omega
      exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using h)
    simp only [sumRange, hb0, hb1, Nat.mul_zero, Nat.zero_add, Nat.sub_self, Nat.mul_one]
    have hsq : q ^ 2 = q * q := by simp [Nat.pow_succ]
    have hp0 : q ^ (0 * (1 - 0 + 1)) = 1 := by simp
    have hpow1 : q ^ (1 * 1 + 1 - 1) = q := by show q ^ 1 = q; exact Nat.pow_one q
    rw [hp0, hpow1]
    have hnb := so_n1_bound q (by omega)
    omega
  · have hn2 : 2 ≤ n := by omega
    have hq2_eq : q ^ 2 = q * q := by simp [Nat.pow_succ]
    have hq2_ge9 : 9 ≤ q ^ 2 := by rw [hq2_eq]; exact Nat.mul_le_mul hq hq
    have hstep1 : (q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1) ≤
        (q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) := by
      rw [sumRange_mul_left, sumRange_mul_left]
      refine sumRange_le (fun k hk => ?_)
      have hkle : k ≤ n := by omega
      have hqb := qbin_upper_bound (x := q * q) (n := n) (k := k) (b := b k)
        (by omega) hkle (hb k hkle)
      rw [← hq2_eq] at hqb
      have hpow_eq : (q ^ 2) ^ (k * (n - k)) = q ^ (2 * k * (n - k)) := by
        rw [← Nat.pow_mul]; congr 1; exact (Nat.mul_assoc 2 k (n - k)).symm
      rw [hpow_eq] at hqb
      have hmul := Nat.mul_le_mul_left (q ^ (2 * k * (n - k + 1))) hqb
      have hexp_eq : 2 * k * (n - k + 1) + 2 * k * (n - k) = 4 * k * (n - k) + 2 * k := by
        have : 2 * k * (n - k + 1) = 2 * k * (n - k) + 2 * k := by rw [Nat.mul_add, Nat.mul_one]
        have h4 : 2 * k * (n - k) + 2 * k * (n - k) = 4 * k * (n - k) := by
          have : 2 * (2 * k * (n - k)) = 4 * k * (n - k) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          omega
        omega
      calc (q ^ 2 - 2) * (q ^ (2 * k * (n - k + 1)) * b k)
          = q ^ (2 * k * (n - k + 1)) * ((q ^ 2 - 2) * b k) := by ac_rfl
        _ ≤ q ^ (2 * k * (n - k + 1)) * ((q ^ 2 - 1) * q ^ (2 * k * (n - k))) := hmul
        _ = (q ^ 2 - 1) * (q ^ (2 * k * (n - k + 1)) * q ^ (2 * k * (n - k))) := by ac_rfl
        _ = (q ^ 2 - 1) * q ^ (4 * k * (n - k) + 2 * k) := by rw [← Nat.pow_add, hexp_eq]
    let N := n * n + n
    have hN_ge6 : 6 ≤ N := by have : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2; omega
    have hgauss_clean : (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) + q ^ N ≤
        q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := by
      have hq4_ge1 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
      have hmid_comb : (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N =
          q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := by
        have h1 : (q ^ 4 - 1) * q ^ N + q ^ N = q ^ 4 * q ^ N := sub_one_mul_add hq4_ge1 (q ^ N)
        have h2 : q ^ (N - 2) * q ^ 6 = q ^ (N + 4) := by rw [← Nat.pow_add]; congr 1; omega
        have h3 : q ^ (N - 2) * q ^ 4 = q ^ (N + 2) := by rw [← Nat.pow_add]; congr 1; omega
        have h4 : q ^ 4 * q ^ N = q ^ (N + 4) := by rw [← Nat.pow_add, Nat.add_comm]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, h2, h3]; omega
      have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
      cases hpar with
      | inl hev =>
        let m := n / 2
        have hm_eq : n = 2 * m := by omega
        have hm_ge1 : 1 ≤ m := by omega
        have hsplit : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) =
            sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m + q ^ N +
            sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m := by
          have ha : n + 1 = (m + 1) + m := by omega
          rw [ha, sumRange_split, sumRange]
          have hmid_exp : 4 * m * (n - m) + 2 * m = N := by
            have : n - m = m := by omega
            rw [this]; simp only [N, hm_eq]
            have : 4 * m * m = (2 * m) * (2 * m) := by
              calc 4 * m * m = (2 * 2) * (m * m) := by rw [Nat.mul_assoc]
                _ = (2 * m) * (2 * m) := by ac_rfl
            rw [this]
          rw [hmid_exp]
        have hleft_le : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m ≤
            sumRange (fun t => q ^ (N - 2 - 4 * (t + 1))) m := by
          rw [sumRange_rev]
          refine sumRange_le (fun t ht => ?_)
          apply Nat.pow_le_pow_right (by omega)
          have h1 : m - 1 - t = m - (t + 1) := by omega
          have h2 : n - (m - (t + 1)) = m + (t + 1) := by omega
          rw [h1, h2]
          have hid := exp_so_even_minus m (t + 1) (by omega)
          have hin := tail_so_plus_ineq (t + 1) (by omega)
          simp only [N, hm_eq] at *; omega
        have hright_le : sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m ≤
            sumRange (fun t => q ^ (N + 2 - 4 * (t + 1))) m := by
          refine sumRange_le (fun t ht => ?_)
          apply Nat.pow_le_pow_right (by omega)
          have h1 : m + 1 + t = m + (t + 1) := by omega
          have h2 : n - (m + (t + 1)) = m - (t + 1) := by omega
          rw [h1, h2]
          have hid := exp_so_even_plus m (t + 1) (by omega)
          have hin := tail_so_minus_ineq (t + 1) (by omega)
          simp only [N, hm_eq] at *; omega
        have h4m_N2 : 4 * m ≤ N - 2 := by
          have hN_val : N = 4 * (m * m) + 2 * m := by
            simp only [N, hm_eq]
            have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
            rw [this]
          have hmm : m ≤ m * m := by
            calc m = m * 1 := (Nat.mul_one m).symm
              _ ≤ m * m := Nat.mul_le_mul_left m hm_ge1
          have h2m_ge2 : 2 ≤ 2 * m := by omega
          omega
        have htb_l := tail_step4_bound (q := q) (A := N - 2) (m := m) (by omega) h4m_N2
        have htb_r := tail_step4_bound (q := q) (A := N + 2) (m := m) (by omega) (by omega)
        rw [hsplit]
        calc (q ^ 4 - 1) * (sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m + q ^ N +
                sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m) + q ^ N
            = (q ^ 4 - 1) * q ^ N +
                (q ^ 4 - 1) * sumRange (fun i => q ^ (4 * (m + 1 + i) * (n - (m + 1 + i)) + 2 * (m + 1 + i))) m +
                (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) m + q ^ N := by
                simp only [Nat.mul_add]; omega
          _ ≤ (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N := by
                have hl := Nat.le_trans (Nat.mul_le_mul_left _ hleft_le) htb_l
                have hr := Nat.le_trans (Nat.mul_le_mul_left _ hright_le) htb_r
                omega
          _ = q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := hmid_comb
      | inr hodd =>
        let m := n / 2
        have hm_eq : n = 2 * m + 1 := by omega
        have hm_ge1 : 1 ≤ m := by omega
        have hsplit : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) =
            sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) + q ^ N +
            sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m := by
          have ha : n + 1 = (m + 2) + m := by omega
          rw [ha, sumRange_split, sumRange]
          have hmid_exp : 4 * (m + 1) * (n - (m + 1)) + 2 * (m + 1) = N := by
            have hid := exp_so_odd_minus m 0 (by omega)
            simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero] at hid
            have hsub : n - (m + 1) = m := by omega
            rw [hsub]; simpa [N, hm_eq] using hid
          rw [hmid_exp]
        have hleft_le : sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) ≤
            sumRange (fun t => q ^ (N + 2 - 4 * (t + 1))) (m + 1) := by
          rw [sumRange_rev]
          refine sumRange_le (fun t ht => ?_)
          apply Nat.pow_le_pow_right (by omega)
          have h1 : m + 1 - 1 - t = m + 1 - (t + 1) := by omega
          have h2 : n - (m + 1 - (t + 1)) = m + (t + 1) := by omega
          rw [h1, h2]
          have hid := exp_so_odd_minus m (t + 1) (by omega)
          have hin := tail_so_minus_ineq (t + 1) (by omega)
          simp only [N, hm_eq] at *; omega
        have hright_le : sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m ≤
            sumRange (fun t => q ^ (N - 2 - 4 * (t + 1))) m := by
          refine sumRange_le (fun t ht => ?_)
          apply Nat.pow_le_pow_right (by omega)
          have h1 : m + 2 + t = m + 1 + (t + 1) := by omega
          have h2 : n - (m + 1 + (t + 1)) = m - (t + 1) := by omega
          rw [h1, h2]
          have hid := exp_so_odd_plus m (t + 1) (by omega)
          have hin := tail_so_plus_ineq (t + 1) (by omega)
          simp only [N, hm_eq] at *; omega
        have hN_val : N = 4 * (m * m + m) + 2 * (m + 1) := by
          simp only [N, hm_eq]
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          have : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
          omega
        have htb_l := tail_step4_bound (q := q) (A := N + 2) (m := m + 1) (by omega) (by omega)
        have htb_r := tail_step4_bound (q := q) (A := N - 2) (m := m) (by omega) (by omega)
        rw [hsplit]
        calc (q ^ 4 - 1) * (sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) + q ^ N +
                sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m) + q ^ N
            = (q ^ 4 - 1) * q ^ N +
                (q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (m + 1) +
                (q ^ 4 - 1) * sumRange (fun i => q ^ (4 * (m + 2 + i) * (n - (m + 2 + i)) + 2 * (m + 2 + i))) m + q ^ N := by
                simp only [Nat.mul_add]; omega
          _ ≤ (q ^ 4 - 1) * q ^ N + q ^ (N + 2) + q ^ (N - 2) + q ^ N := by
                have hl := Nat.le_trans (Nat.mul_le_mul_left _ hleft_le) htb_l
                have hr := Nat.le_trans (Nat.mul_le_mul_left _ hright_le) htb_r
                omega
          _ = q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1) := hmid_comb
    have hfac : (q ^ 2 - 1) * (q ^ 2 + 1) = q ^ 4 - 1 := by
      have h2 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← Nat.pow_add]
      have hle : q ^ 2 ≤ q ^ 4 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (by omega)
      have : (q ^ 2 - 1) * (q ^ 2 + 1) + 1 = q ^ 4 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul, ← h2]; omega
      omega
    have hso := c_so_lt_one_plus_inv_q q hq
    have hpos_pow : 0 < q ^ (N - 2) := Nat.pow_pos (by omega)
    have hN_eq : q ^ (N - 2) * q ^ 2 = q ^ N := by rw [← Nat.pow_add]; congr 1; omega
    have hN1_eq : q ^ (N - 2) * q = q ^ (N - 1) := by
      calc q ^ (N - 2) * q = q ^ (N - 2) * q ^ 1 := by rw [Nat.pow_one]
        _ = q ^ (N - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hcomb_all : (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
        sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
        (q ^ 2 - 1) * q ^ N <
        (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 1) * (q + 1))) +
        (q ^ 2 - 1) * q ^ N := by
      have hl : (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
          sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
          (q ^ 2 - 1) * q ^ N ≤
          (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) := by
        calc (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) *
                sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
                (q ^ 2 - 1) * q ^ N
            = ((q ^ 2 - 1) * (q ^ 2 + 1)) *
                ((q ^ 2 - 2) * sumRange (fun k => q ^ (2 * k * (n - k + 1)) * b k) (n + 1)) +
                (q ^ 2 - 1) * q ^ N := by ac_rfl
          _ ≤ ((q ^ 2 - 1) * (q ^ 2 + 1)) *
                ((q ^ 2 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1)) +
                (q ^ 2 - 1) * q ^ N :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep1) _
          _ = (q ^ 2 - 1) * ((q ^ 4 - 1) * sumRange (fun k => q ^ (4 * k * (n - k) + 2 * k)) (n + 1) + q ^ N) := by
                rw [hfac, Nat.mul_add]; ac_rfl
          _ ≤ (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) :=
                Nat.mul_le_mul_left _ hgauss_clean
      have hlt := Nat.mul_lt_mul_of_pos_left hso hpos_pow
      have hmul := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < q ^ 2 - 1)
      have hr : (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1)) <
          (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 1) * (q + 1))) +
          (q ^ 2 - 1) * q ^ N := by
        calc (q ^ 2 - 1) * (q ^ (N - 2) * (q ^ 6 + q ^ 4 + 1))
            < (q ^ 2 - 1) * (q ^ (N - 2) * ((q + 1) * q * (q ^ 2 - 2) * (q ^ 2 + 1) + q ^ 2)) := hmul
          _ = (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * ((q ^ (N - 2) * q) * (q + 1))) +
                (q ^ 2 - 1) * (q ^ (N - 2) * q ^ 2) := by
                rw [Nat.mul_add, Nat.mul_add]; ac_rfl
          _ = (q ^ 2 - 1) * ((q ^ 2 - 2) * (q ^ 2 + 1) * (q ^ (N - 1) * (q + 1))) +
                (q ^ 2 - 1) * q ^ N := by rw [hN1_eq, hN_eq]
      exact Nat.lt_of_le_of_lt hl hr
    have hc1 := Nat.lt_of_add_lt_add_right hcomb_all
    have hc2 := Nat.lt_of_mul_lt_mul_left hc1
    exact Nat.lt_of_mul_lt_mul_left hc2

/-- Linear bound for `GO^{±,o}(4, F_q)` Lemma 6.1 RHS (`n = 2`, all `q ≥ 1`):
`(q - 1) * (q^4 + 2q^3 + q^2 + 2q + 2) < q^4 * (q + 1)`. -/
theorem go_n2_lin_bound (q : Nat) (hq : 1 ≤ q) :
    (q - 1) * (q ^ 4 + 2 * q ^ 3 + q ^ 2 + 2 * q + 2) < q ^ 4 * (q + 1) := by
  have h1 : (q - 1) * (q ^ 4 + 2 * q ^ 3 + q ^ 2 + 2 * q + 2) +
      (q ^ 4 + 2 * q ^ 3 + q ^ 2 + 2 * q + 2) = q ^ 5 + 2 * q ^ 4 + q ^ 3 + 2 * q ^ 2 + 2 * q := by
    rw [sub_one_mul_add hq]
    have hq5 : q * q ^ 4 = q ^ 5 := by
      calc q * q ^ 4 = q ^ 4 * q := Nat.mul_comm _ _
        _ = q ^ 5 := (Nat.pow_succ q 4).symm
    have hq4 : q * q ^ 3 = q ^ 4 := by
      calc q * q ^ 3 = q ^ 3 * q := Nat.mul_comm _ _
        _ = q ^ 4 := (Nat.pow_succ q 3).symm
    have hq3 : q * q ^ 2 = q ^ 3 := by
      calc q * q ^ 2 = q ^ 2 * q := Nat.mul_comm _ _
        _ = q ^ 3 := (Nat.pow_succ q 2).symm
    have hq2 : q * q = q ^ 2 := by simp [Nat.pow_succ]
    simp only [Nat.mul_add]
    rw [hq5, Nat.mul_left_comm q 2 (q ^ 3), hq4, hq3, Nat.mul_left_comm q 2 q, hq2, Nat.mul_comm q 2]
  have hr : q ^ 4 * (q + 1) = q ^ 5 + q ^ 4 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_succ]
  have hq3_ge : q ^ 2 ≤ q ^ 3 := by
    have : q ^ 2 * 1 ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq
    simpa [Nat.pow_succ] using this
  omega

/-- Linear-bound polynomial positivity for `GO^{±,o}(2n, F_q)` (`n ≥ 3`, `q ≥ 3`) in `v = q - 3`:
`q^6 - 2q^5 - 2q^4 - q^3 - q + 1 = v^6 + 16v^5 + 103v^4 + 335v^3 + 558v^2 + 404v + 52 > 0`. -/
theorem go_n3_lin_poly_pos (q : Nat) (hq : 3 ≤ q) :
    2 * q ^ 5 + 2 * q ^ 4 + q ^ 3 + q < q ^ 6 + 1 := by
  obtain ⟨v, rfl⟩ := (⟨q - 3, by omega⟩ : ∃ v, q = v + 3)
  rw [pow6_v3, pow5_v3, pow4_v3, cube_v3]; omega

/-- Linear uniform bound for `GO^{±,o}(2n, F_q)` Lemma 6.1 RHS for ALL `n ≥ 3`, ALL `q ≥ 3`:
`(q - 1) * (E_n(q) + q^(n-1) * (q^n + 1) * E_{n-1}(q)) < q^(n^2) * (q + 1)`. -/
theorem go_lin_bound_all_ge3 (n q : Nat) (hn : 3 ≤ n) (hq : 3 ≤ q) (b1 b2 : Nat → Nat)
    (hb1 : ∀ k, k ≤ n →
      b1 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - k + 1) k)
    (hb2 : ∀ k, k ≤ n - 1 →
      b2 k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (n - 1 - k + 1) k) :
    (q - 1) * (sumRange (fun k => q ^ (2 * k * (n - k)) * b1 k) (n + 1) +
      q ^ (n - 1) * (q ^ n + 1) *
        sumRange (fun k => q ^ (2 * k * (n - 1 - k)) * b2 k) n) <
      q ^ (n * n) * (q + 1) := by
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have : 9 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [Nat.pow_succ] using this
  let D := (q ^ 2 - 2) * (q ^ 2 + 1)
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  let E_n := sumRange (fun k => q ^ (2 * k * (n - k)) * b1 k) (n + 1)
  let E_n1 := sumRange (fun k => q ^ (2 * k * (n - 1 - k)) * b2 k) n
  have hA_ge_B : 2 * q ^ 3 ≤ q ^ 4 + 1 := by
    have h1 : 3 * q ^ 3 ≤ q ^ 4 := by
      have : q ^ 3 * 3 ≤ q ^ 3 * q := Nat.mul_le_mul_left _ hq
      simpa [Nat.pow_succ, Nat.mul_comm] using this
    omega
  have hqnp1_le : q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3 ≤
      q ^ (n * n) * (q ^ 3 + 1) := by
    have hexp_n : (n - 1) + (n - 1) * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have hexp_n3 : (n - 1) + (n - 1) * (n - 1) + 3 ≤ n * n := by omega
    calc q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3
        = q ^ ((n - 1) + (n - 1) * (n - 1) + n) * q ^ 3 +
            q ^ ((n - 1) + (n - 1) * (n - 1) + 3) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one]
            simp only [← Nat.pow_add]; congr 1 <;> congr 1 <;> omega
      _ ≤ q ^ (n * n) * q ^ 3 + q ^ (n * n) := by
            rw [hexp_n]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hexp_n3) _
      _ = q ^ (n * n) * (q ^ 3 + 1) := by rw [Nat.mul_add, Nat.mul_one]
  -- Key bound: D * q^3 * (E_n + q^(n-1)*(q^n+1)*E_n1) ≤ q^(n^2) * (q^7 + 2*q^6 + q^4 + q^3 + 1)
  have hsum_bound : D * q ^ 3 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1) ≤
      q ^ (n * n) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    cases hpar with
    | inl hev_n =>
      let m := n / 2
      have hm_eq : n = 2 * m := by omega
      have hEn : D * E_n ≤ q ^ (n * n) * (q ^ 4 + 1) := by
        have h := even_sum_even_bound m q (by omega) b1 (fun k hk => by rw [← hm_eq]; exact hb1 k (by omega))
        have hE_eq : sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b1 k) (2 * m + 1) = E_n := by
          simp only [E_n, hm_eq]
        rw [hE_eq, ← hm_eq] at h; exact h
      have hEn1 : D * E_n1 ≤ q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3) := by
        have hm1 : n - 1 = 2 * (m - 1) + 1 := by omega
        have h := even_sum_odd_bound (m - 1) q (by omega) b2 (fun k hk => by rw [← hm1]; exact hb2 k (by omega))
        have hE1_eq : sumRange (fun k => q ^ (2 * k * (2 * (m - 1) + 1 - k)) * b2 k) (2 * (m - 1) + 2) = E_n1 := by
          simp only [E_n1, hm1]; congr 1; omega
        rw [hE1_eq, ← hm1] at h
        calc D * E_n1 ≤ 2 * q ^ ((n - 1) * (n - 1) + 3) := h
          _ = q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3) := by rw [Nat.pow_add]; ac_rfl
      calc D * q ^ 3 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)
          = q ^ 3 * (D * E_n) + q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (D * E_n1) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ q ^ 3 * (q ^ (n * n) * (q ^ 4 + 1)) +
              (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (2 * q ^ 3) := by
              refine Nat.add_le_add (Nat.mul_le_mul_left _ hEn) ?_
              have hre : q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (D * E_n1) ≤
                  q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3)) :=
                Nat.mul_le_mul_left _ hEn1
              have heq : q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (q ^ ((n - 1) * (n - 1)) * (2 * q ^ 3)) =
                  (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (2 * q ^ 3) := by ac_rfl
              omega
        _ ≤ q ^ (n * n) * (q ^ 3 * (q ^ 4 + 1)) +
              q ^ (n * n) * ((q ^ 3 + 1) * (2 * q ^ 3)) := by
              refine Nat.add_le_add
                (by
                  have hre : q ^ 3 * (q ^ (n * n) * (q ^ 4 + 1)) = q ^ (n * n) * (q ^ 3 * (q ^ 4 + 1)) := by ac_rfl
                  rw [hre]; exact Nat.le_refl _) ?_
              have hre := Nat.mul_le_mul_right (2 * q ^ 3) hqnp1_le
              calc (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (2 * q ^ 3)
                  ≤ (q ^ (n * n) * (q ^ 3 + 1)) * (2 * q ^ 3) := hre
                _ = q ^ (n * n) * ((q ^ 3 + 1) * (2 * q ^ 3)) := by rw [Nat.mul_assoc]
        _ ≤ q ^ (n * n) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) := by
              rw [← Nat.mul_add]
              refine Nat.mul_le_mul_left _ ?_
              have hq7 : q ^ 3 * q ^ 4 = q ^ 7 := by rw [← Nat.pow_add]
              have hq6 : q ^ 3 * q ^ 3 = q ^ 6 := by rw [← Nat.pow_add]
              have h1 : q ^ 3 * (q ^ 4 + 1) = q ^ 7 + q ^ 3 := by rw [Nat.mul_add, Nat.mul_one, hq7]
              have h2 : (q ^ 3 + 1) * (2 * q ^ 3) = 2 * q ^ 6 + 2 * q ^ 3 := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm, hq6]
              rw [h1, h2]
              have hq3_le_q4 : q ^ 3 ≤ q ^ 4 := by
                have : q ^ 3 * 1 ≤ q ^ 3 * q := Nat.mul_le_mul_left _ (by omega)
                simpa [Nat.pow_succ] using this
              omega
    | inr hodd_n =>
      let m := n / 2
      have hm_eq : n = 2 * m + 1 := by omega
      have hEn : D * E_n ≤ q ^ (n * n) * (2 * q ^ 3) := by
        have h := even_sum_odd_bound m q (by omega) b1 (fun k hk => by rw [← hm_eq]; exact hb1 k (by omega))
        have hE_eq : sumRange (fun k => q ^ (2 * k * (2 * m + 1 - k)) * b1 k) (2 * m + 2) = E_n := by
          simp only [E_n, hm_eq]
        rw [hE_eq, ← hm_eq] at h
        calc D * E_n ≤ 2 * q ^ (n * n + 3) := h
          _ = q ^ (n * n) * (2 * q ^ 3) := by rw [Nat.pow_add]; ac_rfl
      have hEn1 : D * E_n1 ≤ q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1) := by
        have hm1 : n - 1 = 2 * m := by omega
        have h := even_sum_even_bound m q (by omega) b2 (fun k hk => by rw [← hm1]; exact hb2 k (by omega))
        have hE1_eq : sumRange (fun k => q ^ (2 * k * (2 * m - k)) * b2 k) (2 * m + 1) = E_n1 := by
          simp only [E_n1, hm1]; congr 1; omega
        rw [hE1_eq, ← hm1] at h; exact h
      calc D * q ^ 3 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)
          = q ^ 3 * (D * E_n) + q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (D * E_n1) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ q ^ 3 * (q ^ (n * n) * (2 * q ^ 3)) +
              (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (q ^ 4 + 1) := by
              refine Nat.add_le_add (Nat.mul_le_mul_left _ hEn) ?_
              have hre : q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (D * E_n1) ≤
                  q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1)) :=
                Nat.mul_le_mul_left _ hEn1
              have heq : q ^ (n - 1) * (q ^ n + 1) * q ^ 3 * (q ^ ((n - 1) * (n - 1)) * (q ^ 4 + 1)) =
                  (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (q ^ 4 + 1) := by ac_rfl
              omega
        _ ≤ q ^ (n * n) * (q ^ 3 * (2 * q ^ 3)) +
              q ^ (n * n) * ((q ^ 3 + 1) * (q ^ 4 + 1)) := by
              refine Nat.add_le_add
                (by
                  have hre : q ^ 3 * (q ^ (n * n) * (2 * q ^ 3)) = q ^ (n * n) * (q ^ 3 * (2 * q ^ 3)) := by ac_rfl
                  rw [hre]; exact Nat.le_refl _) ?_
              have hre := Nat.mul_le_mul_right (q ^ 4 + 1) hqnp1_le
              calc (q ^ (n - 1) * (q ^ n + 1) * q ^ ((n - 1) * (n - 1)) * q ^ 3) * (q ^ 4 + 1)
                  ≤ (q ^ (n * n) * (q ^ 3 + 1)) * (q ^ 4 + 1) := hre
                _ = q ^ (n * n) * ((q ^ 3 + 1) * (q ^ 4 + 1)) := by rw [Nat.mul_assoc]
        _ = q ^ (n * n) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) := by
              rw [← Nat.mul_add]; congr 1
              have hq7 : q ^ 3 * q ^ 4 = q ^ 7 := by rw [← Nat.pow_add]
              have hq6 : q ^ 3 * q ^ 3 = q ^ 6 := by rw [← Nat.pow_add]
              have h1 : q ^ 3 * (2 * q ^ 3) = 2 * q ^ 6 := by rw [Nat.mul_left_comm, hq6]
              have h2 : (q ^ 3 + 1) * (q ^ 4 + 1) = q ^ 7 + q ^ 4 + q ^ 3 + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, hq7]; omega
              rw [h1, h2]; omega
  -- Final inequality: (q - 1) * (q^7 + 2*q^6 + q^4 + q^3 + 1) < q^3 * (q + 1) * D
  have hpoly_final : (q - 1) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) <
      q ^ 3 * (q + 1) * D := by
    have hpos := go_n3_lin_poly_pos q hq
    have hq4 : q ^ 4 = q * q ^ 3 := by
      calc q ^ 4 = q ^ 3 * q := Nat.pow_succ q 3
        _ = q * q ^ 3 := Nat.mul_comm _ _
    have hq5 : q ^ 5 = q * q ^ 4 := by
      calc q ^ 5 = q ^ 4 * q := Nat.pow_succ q 4
        _ = q * q ^ 4 := Nat.mul_comm _ _
    have hq6 : q ^ 6 = q * q ^ 5 := by
      calc q ^ 6 = q ^ 5 * q := Nat.pow_succ q 5
        _ = q * q ^ 5 := Nat.mul_comm _ _
    have hq7 : q ^ 7 = q * q ^ 6 := by
      calc q ^ 7 = q ^ 6 * q := Nat.pow_succ q 6
        _ = q * q ^ 6 := Nat.mul_comm _ _
    have hq8 : q ^ 8 = q * q ^ 7 := by
      calc q ^ 8 = q ^ 7 * q := Nat.pow_succ q 7
        _ = q * q ^ 7 := Nat.mul_comm _ _
    have hlhs : (q - 1) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) +
        (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1) =
        q ^ 8 + 2 * q ^ 7 + q ^ 5 + q ^ 4 + q := by
      rw [sub_one_mul_add (by omega : 1 ≤ q)]
      simp only [Nat.mul_add, Nat.mul_one]
      rw [hq8, Nat.mul_left_comm q 2 (q ^ 6), hq7, hq5, hq4]
    have hD_exp : D + (q ^ 2 + 2) = q ^ 4 := by
      change (q ^ 2 - 2) * (q ^ 2 + 1) + (q ^ 2 + 2) = q ^ 4
      have h4' : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Nat.pow_add]
      have h2le : 2 * q ^ 2 ≤ q ^ 4 := by rw [← h4']; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, ← h4']; omega
    have hrhs_exp : q ^ 3 * (q + 1) * D + q ^ 3 * (q + 1) * (q ^ 2 + 2) = q ^ 8 + q ^ 7 := by
      rw [← Nat.mul_add, hD_exp, Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have h1 : q ^ 3 * q * q ^ 4 = q ^ 8 := by rw [← Nat.pow_succ, ← Nat.pow_add]
      have h2 : q ^ 3 * q ^ 4 = q ^ 7 := by rw [← Nat.pow_add]
      rw [h1, h2]
    have hsub_t : q ^ 3 * (q + 1) * (q ^ 2 + 2) = q ^ 6 + q ^ 5 + 2 * q ^ 4 + 2 * q ^ 3 := by
      have ha : q ^ 3 * (q + 1) = q ^ 4 + q ^ 3 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_succ]
      rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : q ^ 4 * q ^ 2 = q ^ 6 := by rw [← Nat.pow_add]
      have h2 : q ^ 3 * q ^ 2 = q ^ 5 := by rw [← Nat.pow_add]
      rw [h1, h2]; omega
    have hstep_pos : q ^ 6 + 2 * q ^ 5 + 2 * q ^ 4 + q ^ 3 + q < q ^ 7 + q ^ 6 + 1 := by
      have hq6_le_q7 : q ^ 6 ≤ q ^ 7 := by
        rw [hq7]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  have hstep_final : (D * q ^ 3) * ((q - 1) * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)) <
      (D * q ^ 3) * (q ^ (n * n) * (q + 1)) := by
    have hpos_pow : 0 < q ^ (n * n) := Nat.pow_pos (by omega)
    calc (D * q ^ 3) * ((q - 1) * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1))
        = (q - 1) * (D * q ^ 3 * (E_n + q ^ (n - 1) * (q ^ n + 1) * E_n1)) := by ac_rfl
      _ ≤ (q - 1) * (q ^ (n * n) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1)) :=
            Nat.mul_le_mul_left _ hsum_bound
      _ = q ^ (n * n) * ((q - 1) * (q ^ 7 + 2 * q ^ 6 + q ^ 4 + q ^ 3 + 1)) := by ac_rfl
      _ < q ^ (n * n) * (q ^ 3 * (q + 1) * D) := Nat.mul_lt_mul_of_pos_left hpoly_final hpos_pow
      _ = (D * q ^ 3) * (q ^ (n * n) * (q + 1)) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hstep_final

/-- Stronger even-dimension bound for `GO^{±,o}(4l, F_q)` via Vinroot eq. (6.2):
`(q - 1) * E_{2l}(q) < q^(4l^2 + 1) - q^(4l^2 - 1)` (i.e. `< q^(4l^2 + 1)(1 - q^{-2})`) for `l ≥ 1, q ≥ 3`. -/
theorem go_even_4l_bound_all_ge1 (l q : Nat) (hl : 1 ≤ l) (hq : 3 ≤ q) (b : Nat → Nat)
    (hb : ∀ k, k ≤ 2 * l →
      b k * prodPowSubOne (q * q) 1 k = prodPowSubOne (q * q) (2 * l - k + 1) k) :
    (q - 1) * sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) +
      q ^ ((2 * l) * (2 * l) - 1) <
      q ^ ((2 * l) * (2 * l) + 1) := by
  have hev := even_sum_even_bound l q (by omega) b hb
  have hc := c_even_lt_one_plus_inv_q q hq
  have h4l2_eq : (2 * l) * (2 * l) = ((2 * l) * (2 * l) - 1) + 1 := by
    have h2l : 2 ≤ 2 * l := by omega
    have : 4 ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h2l h2l
    omega
  have hp_eq : q ^ ((2 * l) * (2 * l)) = q ^ ((2 * l) * (2 * l) - 1) * q := by
    have hs : q ^ ((2 * l) * (2 * l) - 1 + 1) = q ^ ((2 * l) * (2 * l) - 1) * q := Nat.pow_succ q _
    rw [← h4l2_eq] at hs; exact hs
  have hp2_eq : q ^ ((2 * l) * (2 * l) + 1) = q ^ ((2 * l) * (2 * l) - 1) * q ^ 2 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsq : q ^ 2 = q * q := by simp [Nat.pow_succ]
  have hlt_e : sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) <
      q ^ ((2 * l) * (2 * l) - 1) * (q + 1) := by
    have hpow_pos : 0 < q ^ ((2 * l) * (2 * l) - 1) := Nat.pow_pos (by omega)
    have hmul1 : q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
        sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)) ≤
        q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q := by
      calc q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1))
          ≤ q * (q ^ ((2 * l) * (2 * l)) * (q ^ 4 + 1)) := Nat.mul_le_mul_left q hev
        _ = q * ((q ^ ((2 * l) * (2 * l) - 1) * q) * (q ^ 4 + 1)) := by rw [hp_eq]
        _ = q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q := by ac_rfl
    have hmul2 : q ^ ((2 * l) * (2 * l) - 1) * (q * (q ^ 4 + 1)) * q <
        q ^ ((2 * l) * (2 * l) - 1) * ((q + 1) * (q ^ 2 - 2) * (q ^ 2 + 1)) * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hc hpow_pos) (by omega)
    have hcomb := Nat.lt_of_le_of_lt hmul1 hmul2
    have hcomb' : (q * (q ^ 2 - 2) * (q ^ 2 + 1)) *
        sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) <
        (q * (q ^ 2 - 2) * (q ^ 2 + 1)) * (q ^ ((2 * l) * (2 * l) - 1) * (q + 1)) := by
      calc (q * (q ^ 2 - 2) * (q ^ 2 + 1)) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)
          = q * ((q ^ 2 - 2) * (q ^ 2 + 1) *
              sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1)) := by ac_rfl
        _ < q ^ ((2 * l) * (2 * l) - 1) * ((q + 1) * (q ^ 2 - 2) * (q ^ 2 + 1)) * q := hcomb
        _ = (q * (q ^ 2 - 2) * (q ^ 2 + 1)) * (q ^ ((2 * l) * (2 * l) - 1) * (q + 1)) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hcomb'
  have hmul_q1 := Nat.mul_lt_mul_of_pos_left hlt_e (by omega : 0 < q - 1)
  have hdiff : (q - 1) * (q + 1) + 1 = q ^ 2 := by
    have hq_le : q ≤ q ^ 2 := by
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * q := Nat.mul_le_mul_left q (by omega)
        _ = q ^ 2 := hsq.symm
    rw [hsq, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
    rw [hsq] at hq_le
    omega
  calc (q - 1) * sumRange (fun k => q ^ (2 * k * (2 * l - k)) * b k) (2 * l + 1) +
          q ^ ((2 * l) * (2 * l) - 1)
      < (q - 1) * (q ^ ((2 * l) * (2 * l) - 1) * (q + 1)) +
          q ^ ((2 * l) * (2 * l) - 1) := Nat.add_lt_add_right hmul_q1 _
    _ = q ^ ((2 * l) * (2 * l) - 1) * ((q - 1) * (q + 1)) +
          q ^ ((2 * l) * (2 * l) - 1) * 1 := by
          rw [Nat.mul_one]; ac_rfl
    _ = q ^ ((2 * l) * (2 * l) - 1) * ((q - 1) * (q + 1) + 1) := (Nat.mul_add _ _ _).symm
    _ = q ^ ((2 * l) * (2 * l) + 1) := by rw [hdiff, hp2_eq]

end VinrootClassical
