module

public import Mathlib
public import RobustSensitivity.Cube

@[expose] public section

/-!
# Clifford-type signed matrices on the cube

This file formalizes Lemma 2.1 and Lemma 2.2 of the paper. The cube is `ι → ZMod 2` for a finite
linearly ordered type `ι`. All matrices are real, indexed by the cube, and of the form `mono φ c`.
The trace is the unnormalized `Matrix.trace`.

* `gam i` is the matrix `γ_i` of (2.1), and `Amat z = ∑ i, z i • γ_i`.
* Lemma 2.1 is `gam_mul_self` (`γ_i ^ 2 = 1`), `gam_anticomm` (`γ_i γ_k = -γ_k γ_i` for `i ≠ k`)
  and `Amat_mul_self` (equation (2.2): `A * A = (∑ i, z i ^ 2) • 1`).
* `Bm g i` and `Cm g i` are the sensitive and the insensitive part of `γ_i`; `Bmat g z` and
  `Cmat g z` are the matrices `B` and `C` of the paper (`Bmat_eq`, `Cmat_eq` are the formulas
  `B = (A - G A G) / 2` and `C = (A + G A G) / 2` by which the paper defines them).
* `Gmat g` is `G`, and `Gam g` is `Γ = G P` (`Gam_eq_mul`).
* Lemma 2.2 is `trace_Gam_mul_B_pow`: `trace (Γ * B ^ (e + e)) = (∑ i, z i ^ 2) ^ e * trace Γ`
  for every natural number `e`.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

noncomputable section

/-! ## Diagonal matrices and monomial matrices -/

section diag

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

private lemma diagonal_mul_mono (a : α → R) (φ : α → α) (c : α → R) :
    Matrix.diagonal a * mono φ c = mono φ (fun u => a (φ u) * c u) := by
  rw [← mono_id, mono_mul_mono]
  rfl

private lemma mono_mul_diagonal (φ : α → α) (c : α → R) (a : α → R) :
    mono φ c * Matrix.diagonal a = mono φ (fun u => c u * a u) := by
  rw [← mono_id, mono_mul_mono]
  rfl

end diag

/-! ## Signs and the diagonal matrices `G` and `Γ`

Nothing in this section uses an order on the coordinates. -/

section signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The effect of the flip of coordinate `k` on a product of signs. -/
lemma prod_sg_add_single (s : Finset ι) (u : ι → ZMod 2) (k : ι) :
    ∏ j ∈ s, sg ((u + Pi.single k 1 : ι → ZMod 2) j)
      = (if k ∈ s then -1 else 1) * ∏ j ∈ s, sg (u j) := by
  have h : ∀ j, sg ((u + Pi.single k 1 : ι → ZMod 2) j)
      = (if k = j then (-1 : ℝ) else 1) * sg (u j) := by
    intro j
    rw [Pi.add_apply, sg_add, mul_comm]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hjk : ¬ j = k := fun e => hkj e.symm
      simp [hkj, hjk]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq]

/-- The flip of one coordinate changes the sign `(-1)^|u|`. -/
lemma prod_sg_add_single_univ (u : ι → ZMod 2) (k : ι) :
    ∏ j, sg ((u + Pi.single k 1 : ι → ZMod 2) j) = -∏ j, sg (u j) := by
  rw [prod_sg_add_single]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma abs_prod_sg (s : Finset ι) (u : ι → ZMod 2) : |∏ j ∈ s, sg (u j)| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ => abs_sg _

variable (g : (ι → ZMod 2) → ℝ)

/-- The matrix `G = diag (g u)`. -/
def Gmat : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := Matrix.diagonal g

/-- The diagonal entries `g u * (-1)^|u|` of `Γ`. -/
def gcoef (u : ι → ZMod 2) : ℝ := g u * ∏ i, sg (u i)

/-- The matrix `Γ = G P = diag (g u * (-1)^|u|)`. -/
def Gam : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := Matrix.diagonal (gcoef g)

/-- `Γ = G P` with `P = diag ((-1)^|u|)`, as in the paper. -/
lemma Gam_eq_mul : Gam g = Gmat g * Matrix.diagonal (fun u => ∏ i, sg (u i)) := by
  unfold Gam Gmat
  rw [Matrix.diagonal_mul_diagonal]
  rfl

/-- The unnormalized trace of `Γ` is `2^d ĝ([d])`. -/
lemma trace_Gam : (Gam g).trace = ∑ u, g u * ∏ i, sg (u i) := by
  unfold Gam
  rw [Matrix.trace_diagonal]
  rfl

lemma Gam_mul_mono (φ : (ι → ZMod 2) → ι → ZMod 2) (c : (ι → ZMod 2) → ℝ) :
    Gam g * mono φ c = mono φ (fun u => gcoef g (φ u) * c u) :=
  diagonal_mul_mono _ _ _

lemma mono_mul_Gam (φ : (ι → ZMod 2) → ι → ZMod 2) (c : (ι → ZMod 2) → ℝ) :
    mono φ c * Gam g = mono φ (fun u => c u * gcoef g u) :=
  mono_mul_diagonal _ _ _

variable {g}

omit [DecidableEq ι] in
lemma abs_gcoef (hg : ∀ u, g u = 1 ∨ g u = -1) (u : ι → ZMod 2) : |gcoef g u| = 1 := by
  unfold gcoef
  rw [abs_mul, abs_prod_sg, mul_one]
  rcases hg u with h | h <;> simp [h]

lemma Gmat_mul_self (hg : ∀ u, g u = 1 ∨ g u = -1) : Gmat g * Gmat g = 1 := by
  unfold Gmat
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun u => g u * g u) = fun _ => (1 : ℝ) := by
    funext u
    rcases hg u with h | h <;> simp [h]
  rw [h, Matrix.diagonal_one]

end signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- The sign `(-1)^(u_1 + ⋯ + u_{i-1})` of (2.1): the product of the signs of the coordinates
before `i`. -/
def sgnBefore (i : ι) (u : ι → ZMod 2) : ℝ := ∏ j ∈ univ.filter (· < i), sg (u j)

/-- The flip of coordinate `k` reverses the sign `sgnBefore i` if `k < i` and does not change it
otherwise. -/
lemma sgnBefore_add_single (i k : ι) (u : ι → ZMod 2) :
    sgnBefore i (u + Pi.single k 1) = (if k < i then -1 else 1) * sgnBefore i u := by
  unfold sgnBefore
  rw [prod_sg_add_single]
  simp

omit [DecidableEq ι] in
lemma sgnBefore_mul_self (i : ι) (u : ι → ZMod 2) : sgnBefore i u * sgnBefore i u = 1 := by
  unfold sgnBefore
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => sg_mul_self _

omit [DecidableEq ι] in
lemma abs_sgnBefore (i : ι) (u : ι → ZMod 2) : |sgnBefore i u| = 1 :=
  abs_prod_sg _ u

/-! ## Lemma 2.1 -/

/-- The matrix `γ_i` of (2.1): `γ_i δ_u = (-1)^(u_1 + ⋯ + u_{i-1}) δ_(u ⊕ e_i)`. -/
def gam (i : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := mono (flipMap i) (sgnBefore i)

/-- Lemma 2.1, first part: `γ_i ^ 2 = I`. -/
lemma gam_mul_self (i : ι) : gam i * gam i = 1 := by
  unfold gam
  rw [mono_mul_mono]
  have h1 : (flipMap i ∘ flipMap i : (ι → ZMod 2) → ι → ZMod 2) = id := by
    funext u
    exact add_single_add_single u i
  have h2 : (fun u : ι → ZMod 2 => sgnBefore i (flipMap i u) * sgnBefore i u) = fun _ => 1 := by
    funext u
    rw [flipMap, sgnBefore_add_single, ite_eq_right (lt_irrefl i), one_mul, sgnBefore_mul_self]
  rw [h1, h2, mono_id_one]

lemma gam_mul_gam_of_lt {i k : ι} (h : i < k) : gam i * gam k = -(gam k * gam i) := by
  unfold gam
  rw [mono_mul_mono, mono_mul_mono, mono_neg]
  have h1 : (flipMap i ∘ flipMap k : (ι → ZMod 2) → ι → ZMod 2) = flipMap k ∘ flipMap i := by
    funext u
    exact add_single_comm u k i
  rw [h1]
  congr 1
  funext u
  simp only [flipMap]
  rw [sgnBefore_add_single, sgnBefore_add_single, ite_eq_right (not_lt.2 h.le), ite_eq_left h]
  ring

/-- Lemma 2.1, second part: `γ_i γ_k = -γ_k γ_i` for `i ≠ k`. -/
lemma gam_anticomm {i k : ι} (h : i ≠ k) : gam i * gam k = -(gam k * gam i) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact gam_mul_gam_of_lt h
  · rw [gam_mul_gam_of_lt h, neg_neg]

/-- The matrix `A = ∑ i, z_i γ_i`. -/
def Amat (z : ι → ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := ∑ i, z i • gam i

/-- Lemma 2.1 of the paper, equation (2.2): `(∑ i, z_i γ_i)^2 = (∑ i, z_i^2) I`. -/
theorem Amat_mul_self (z : ι → ℝ) :
    Amat z * Amat z = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
  have hsum : Amat z * Amat z = ∑ i, ∑ k, (z i * z k) • (gam i * gam k) := by
    unfold Amat
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm]
  have hswap : Amat z * Amat z = ∑ i, ∑ k, (z i * z k) • (gam k * gam i) := by
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  -- the cross terms cancel in pairs
  have hterm : ∀ i, ∑ k, (z i * z k) • (gam i * gam k) + ∑ k, (z i * z k) • (gam k * gam i)
      = (2 * z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [gam_mul_self, ← add_smul]
      congr 1
      ring
    · intro k _ hk
      rw [gam_anticomm (Ne.symm hk), smul_neg, neg_add_cancel]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : (2 : ℝ) • (Amat z * Amat z)
      = (2 : ℝ) • ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)) := by
    rw [two_smul]
    nth_rewrite 1 [hsum]
    rw [hswap, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hterm i,
      ← Finset.sum_smul, ← Finset.mul_sum, mul_smul]
  exact smul_right_injective _ (two_ne_zero) h2

/-! ## The sensitive and the insensitive part -/

section parts

variable (g : (ι → ZMod 2) → ℝ)

/-- The coefficients of the sensitive part of `γ_i`. -/
def bcoef (i : ι) (u : ι → ZMod 2) : ℝ := if Sens g u i then sgnBefore i u else 0

/-- The coefficients of the insensitive part of `γ_i`. -/
def ccoef (i : ι) (u : ι → ZMod 2) : ℝ := if Sens g u i then 0 else sgnBefore i u

/-- The matrix `B_i`: it agrees with `γ_i` on the sensitive edges in direction `i` and vanishes
elsewhere. -/
def Bm (i : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := mono (flipMap i) (bcoef g i)

/-- The matrix that agrees with `γ_i` on the insensitive edges in direction `i` and vanishes
elsewhere. -/
def Cm (i : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := mono (flipMap i) (ccoef g i)

/-- The matrix `B` of the paper: the sensitive part of `A`. -/
def Bmat (z : ι → ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := ∑ i, z i • Bm g i

/-- The matrix `C` of the paper: the insensitive part of `A`. -/
def Cmat (z : ι → ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := ∑ i, z i • Cm g i

/-- The coefficients of `B_i` vanish off the sensitive edges and are `±1` on them. -/
lemma abs_bcoef_le (i : ι) (u : ι → ZMod 2) : |bcoef g i u| ≤ if Sens g u i then 1 else 0 := by
  unfold bcoef
  by_cases h : Sens g u i
  · rw [ite_eq_left h, ite_eq_left h, abs_sgnBefore]
  · rw [ite_eq_right h, ite_eq_right h, abs_zero]

/-! ### Step 1 of the proof of Lemma 2.2: `A = B + C` and `G A G = C - B` -/

lemma gam_eq_add (i : ι) : gam i = Bm g i + Cm g i := by
  unfold gam Bm Cm
  rw [mono_add]
  congr 1
  funext u
  by_cases h : Sens g u i <;> simp [bcoef, ccoef, h]

lemma Amat_eq_add (z : ι → ℝ) : Amat z = Bmat g z + Cmat g z := by
  unfold Amat Bmat Cmat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gam_eq_add g i, smul_add]

variable {g}

lemma G_gam_G (hg : ∀ u, g u = 1 ∨ g u = -1) (i : ι) :
    Gmat g * gam i * Gmat g = Cm g i - Bm g i := by
  unfold Gmat gam Bm Cm
  rw [diagonal_mul_mono, mono_mul_diagonal, mono_sub]
  congr 1
  funext u
  have h := mul_eq_of_sens hg u i
  unfold bcoef ccoef
  by_cases hs : Sens g u i
  · rw [ite_eq_left hs] at h
    rw [ite_eq_left hs, ite_eq_left hs]
    linear_combination (sgnBefore i u) * h
  · rw [ite_eq_right hs] at h
    rw [ite_eq_right hs, ite_eq_right hs]
    linear_combination (sgnBefore i u) * h

lemma G_A_G (hg : ∀ u, g u = 1 ∨ g u = -1) (z : ι → ℝ) :
    Gmat g * Amat z * Gmat g = Cmat g z - Bmat g z := by
  unfold Amat Cmat Bmat
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, G_gam_G hg, smul_sub]

/-- The formula by which the paper defines `B`. -/
lemma Bmat_eq (hg : ∀ u, g u = 1 ∨ g u = -1) (z : ι → ℝ) :
    Bmat g z = (1 / 2 : ℝ) • (Amat z - Gmat g * Amat z * Gmat g) := by
  have h : Amat z - Gmat g * Amat z * Gmat g = (2 : ℝ) • Bmat g z := by
    rw [G_A_G hg, Amat_eq_add g, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- The formula by which the paper defines `C`. -/
lemma Cmat_eq (hg : ∀ u, g u = 1 ∨ g u = -1) (z : ι → ℝ) :
    Cmat g z = (1 / 2 : ℝ) • (Amat z + Gmat g * Amat z * Gmat g) := by
  have h : Amat z + Gmat g * Amat z * Gmat g = (2 : ℝ) • Cmat g z := by
    rw [G_A_G hg, Amat_eq_add g, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-! ### Step 2: `B^2 + C^2 = q I` -/

lemma B_sq_add_C_sq (hg : ∀ u, g u = 1 ∨ g u = -1) (z : ι → ℝ) :
    Bmat g z * Bmat g z + Cmat g z * Cmat g z
      = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
  have h1 : (Bmat g z + Cmat g z) * (Bmat g z + Cmat g z)
      = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
    rw [← Amat_eq_add, Amat_mul_self]
  have h2 : (Cmat g z - Bmat g z) * (Cmat g z - Bmat g z)
      = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
    rw [← G_A_G hg]
    calc Gmat g * Amat z * Gmat g * (Gmat g * Amat z * Gmat g)
        = Gmat g * (Amat z * (Gmat g * Gmat g) * Amat z) * Gmat g := by
          simp only [Matrix.mul_assoc]
      _ = Gmat g * (Amat z * Amat z) * Gmat g := by rw [Gmat_mul_self hg, Matrix.mul_one]
      _ = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) := by
          rw [Amat_mul_self, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Gmat_mul_self hg]
  have h3 : (Bmat g z * Bmat g z + Cmat g z * Cmat g z)
      + (Bmat g z * Bmat g z + Cmat g z * Cmat g z)
      = (Bmat g z + Cmat g z) * (Bmat g z + Cmat g z)
        + (Cmat g z - Bmat g z) * (Cmat g z - Bmat g z) := by
    noncomm_ring
  rw [h1, h2] at h3
  have h4 : (2 : ℝ) • (Bmat g z * Bmat g z + Cmat g z * Cmat g z)
      = (2 : ℝ) • ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)) := by
    rw [two_smul, two_smul]
    exact h3
  exact smul_right_injective _ (two_ne_zero) h4

/-! ### Step 3: `Γ C = -C Γ` -/

variable (g)

lemma Gam_mul_Cm (i : ι) : Gam g * Cm g i = -(Cm g i * Gam g) := by
  unfold Cm
  rw [Gam_mul_mono, mono_mul_Gam, mono_neg]
  congr 1
  funext u
  unfold ccoef
  by_cases hs : Sens g u i
  · rw [ite_eq_left hs]
    ring
  · have hgu : g (u + Pi.single i 1) = g u := not_not.1 hs
    rw [ite_eq_right hs]
    unfold gcoef
    rw [flipMap, hgu, prod_sg_add_single_univ]
    ring

lemma Gam_mul_Cmat (z : ι → ℝ) : Gam g * Cmat g z = -(Cmat g z * Gam g) := by
  unfold Cmat
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Gam_mul_Cm, smul_neg]

/-! ### Step 4: `tr (Γ C^m) = 0` for `m ≥ 1` -/

lemma trace_Gam_mul_C_pow (z : ι → ℝ) (m : ℕ) : (Gam g * Cmat g z ^ (m + 1)).trace = 0 := by
  have h : (Gam g * Cmat g z ^ (m + 1)).trace = -(Gam g * Cmat g z ^ (m + 1)).trace := by
    calc (Gam g * Cmat g z ^ (m + 1)).trace
        = (Gam g * Cmat g z * Cmat g z ^ m).trace := by rw [pow_succ', Matrix.mul_assoc]
      _ = -(Cmat g z * (Gam g * Cmat g z ^ m)).trace := by
          rw [Gam_mul_Cmat, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -(Gam g * Cmat g z ^ m * Cmat g z).trace := by rw [Matrix.trace_mul_comm]
      _ = -(Gam g * Cmat g z ^ (m + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]
  linarith

/-! ### Step 5: the binomial expansion, as an induction on the exponent -/

/-- The terms with `j ≥ 1` of the binomial expansion of `(q I - C^2)^e`, multiplied by a positive
power of `C`, have trace zero against `Γ`. -/
lemma trace_Gam_mul_C_pow_mul (z : ι → ℝ) (e : ℕ) : ∀ j : ℕ,
    (Gam g * Cmat g z ^ (j + 1)
      * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
          - Cmat g z * Cmat g z) ^ e).trace = 0 := by
  induction e with
  | zero =>
    intro j
    rw [pow_zero, Matrix.mul_one]
    exact trace_Gam_mul_C_pow g z j
  | succ e ih =>
    intro j
    have h : Gam g * Cmat g z ^ (j + 1)
        * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
            - Cmat g z * Cmat g z) ^ (e + 1)
        = (∑ i, z i ^ 2) • (Gam g * Cmat g z ^ (j + 1)
            * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
              - Cmat g z * Cmat g z) ^ e)
          - Gam g * Cmat g z ^ (j + 2 + 1)
            * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
              - Cmat g z * Cmat g z) ^ e := by
      rw [pow_succ' _ e, ← Matrix.mul_assoc, Matrix.mul_assoc (Gam g), Matrix.mul_sub,
        Matrix.mul_smul, Matrix.mul_one, ← pow_two, ← pow_add, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [h, Matrix.trace_sub, Matrix.trace_smul, ih j, ih (j + 2), smul_zero, sub_zero]

variable {g}

/-- Lemma 2.2 of the paper (with the unnormalized trace, and for every even power):
`tr (Γ B^(2e)) = q^e tr Γ`, where `q = ∑ i, z_i^2`. -/
theorem trace_Gam_mul_B_pow (hg : ∀ u, g u = 1 ∨ g u = -1) (z : ι → ℝ) (e : ℕ) :
    (Gam g * Bmat g z ^ (e + e)).trace = (∑ i, z i ^ 2) ^ e * (Gam g).trace := by
  have hB : Bmat g z * Bmat g z
      = (∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) - Cmat g z * Cmat g z :=
    eq_sub_of_add_eq (B_sq_add_C_sq hg z)
  rw [← two_mul, pow_mul, pow_two, hB]
  induction e with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, one_mul]
  | succ e ih =>
    have h : Gam g * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
          - Cmat g z * Cmat g z) ^ (e + 1)
        = (∑ i, z i ^ 2) • (Gam g
            * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
              - Cmat g z * Cmat g z) ^ e)
          - Gam g * Cmat g z ^ (1 + 1)
            * ((∑ i, z i ^ 2) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ)
              - Cmat g z * Cmat g z) ^ e := by
      rw [pow_succ' _ e, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        ← pow_two, Matrix.sub_mul, Matrix.smul_mul]
    rw [h, Matrix.trace_sub, Matrix.trace_smul, ih, trace_Gam_mul_C_pow_mul g z e 1, sub_zero,
      smul_eq_mul, pow_succ']
    ring

end parts

end

end RobustSensitivity
