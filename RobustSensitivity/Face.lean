module

public import Mathlib
public import RobustSensitivity.Cube
public import RobustSensitivity.Clifford

@[expose] public section

/-!
# Section 2 of the paper: closed walks on the sensitive edges of a cube

The result of this file is Proposition 2.4: for `g : {0,1}^d → {1,-1}`,
`d! * |ĝ([d])| ≤ 2^(-d) * W(g)`, stated here without the two normalizations by `2^d`.

The proof follows the paper. Lemma 2.2 (`trace_Gam_mul_B_pow`, in `Clifford.lean`) is an identity
between two polynomial functions of `z : ι → ℝ`. The identity of functions is turned into an
identity of polynomials by `MvPolynomial.funext`, and the coefficients of the monomial
`∏ i, X i ^ 2` on the two sides are compared (`sum_twofold_of_eval_eq`). The left-hand side is
expanded along words (`trace_Gam_mul_B_pow_expand`), and each trace along a word is bounded by a
number of walks (`abs_trace_Gam_mul_wprod_le`).
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

/-! ## Words: exponent vectors, words with every letter once, reversal -/

/-- The exponent vector of the monomial `∏ p, X (w p) ^ c`: the exponent of `X i` is `c` times
the number of occurrences of `i` in the word `w`. -/
private lemma sum_single_apply {ι : Type*} [DecidableEq ι] {k : ℕ} (w : Fin k → ι) (c : ℕ)
    (i : ι) : (∑ p, Finsupp.single (w p) c : ι →₀ ℕ) i = c * #{p | w p = i} := by
  rw [Finsupp.finsetSum_apply, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : w p = i
  · simp [h]
  · simp [h]

/-- The monomial `∏ p, X (w p)` is `∏ i, X i ^ 2` exactly when every letter occurs twice in `w`. -/
private lemma sum_single_one_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (w : Fin k → ι) (m : ι →₀ ℕ) (hm : ∀ i, m i = 2) :
    (∑ p, Finsupp.single (w p) 1 = m) ↔ IsTwofold w := by
  unfold IsTwofold
  rw [DFunLike.ext_iff]
  refine forall_congr' fun i => ?_
  rw [sum_single_apply, hm, one_mul]

/-- The monomial `∏ j, X (v j) ^ 2` is `∏ i, X i ^ 2` exactly when every letter occurs once in
`v`. -/
private lemma sum_single_two_eq_iff {ι : Type*} [DecidableEq ι] {k : ℕ} (v : Fin k → ι)
    (m : ι →₀ ℕ) (hm : ∀ i, m i = 2) :
    (∑ j, Finsupp.single (v j) 2 = m) ↔ ∀ i, #{j | v j = i} = 1 := by
  rw [DFunLike.ext_iff]
  refine forall_congr' fun i => ?_
  rw [sum_single_apply, hm]
  omega

/-- A word in which every letter occurs exactly once is a bijection. -/
private lemma card_fiber_eq_one_iff {ι : Type*} [DecidableEq ι] {k : ℕ} (v : Fin k → ι) :
    (∀ i, #{j | v j = i} = 1) ↔ Function.Bijective v := by
  rw [Function.bijective_iff_existsUnique]
  refine forall_congr' fun i => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : ∀ j, v j = i ↔ j = a := by
      intro j
      have := Finset.ext_iff.1 ha j
      simpa using this
    exact ⟨a, (hmem a).2 rfl, fun j hj => (hmem j).1 hj⟩
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hu j h, fun h => h ▸ ha⟩

/-- The number of words of length `d` over an alphabet with `d` letters in which every letter
occurs exactly once is `d!` (Step 1 of the proof of Proposition 2.4). -/
private lemma card_onefold {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : Fintype.card ι = d) :
    #{v : Fin d → ι | ∀ i, #{j | v j = i} = 1} = d.factorial := by
  rw [← Fintype.card_subtype]
  have E : {v : Fin d → ι // ∀ i, #{j | v j = i} = 1} ≃ (Fin d ≃ ι) :=
    { toFun := fun v => Equiv.ofBijective v.1 ((card_fiber_eq_one_iff v.1).1 v.2)
      invFun := fun f => ⟨f, (card_fiber_eq_one_iff _).2 f.bijective⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun f => Equiv.ext fun _ => rfl }
  rw [Fintype.card_congr E, Fintype.card_equiv (Fintype.equivFinOfCardEq hd).symm,
    Fintype.card_fin]

/-- The list of the reversed word is the reversed list. -/
private lemma ofFn_rev {ι : Type*} {k : ℕ} (w : Fin k → ι) :
    List.ofFn (fun j => w j.rev) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < k := by simpa using h1
    rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, List.length_ofFn]
    omega

private lemma isTwofold_rev {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (w : Fin k → ι) :
    IsTwofold (fun j => w j.rev) ↔ IsTwofold w := by
  unfold IsTwofold
  refine forall_congr' fun i => ?_
  have h : #{p : Fin k | w p.rev = i} = #{p : Fin k | w p = i} := by
    refine Finset.card_bij (fun p _ => p.rev) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p _ q _ h
      exact Fin.rev_injective h
    · intro q hq
      exact ⟨q.rev, by simpa using hq, Fin.rev_rev q⟩
  rw [h]

/-- A sum over all words does not change when every word is reversed. -/
private lemma sum_rev {ι M : Type*} [Fintype ι] [AddCommMonoid M] {k : ℕ}
    (F : (Fin k → ι) → M) : ∑ w : Fin k → ι, F (fun j => w j.rev) = ∑ w, F w := by
  have hinv : Function.Involutive (fun (w : Fin k → ι) (j : Fin k) => w j.rev) := by
    intro w
    funext j
    simp
  exact Fintype.sum_equiv (hinv.toPerm _) _ _ (fun w => rfl)

/-! ## The polynomial identity and the coefficient of `∏ i, X i ^ 2` -/

open MvPolynomial in
private lemma prod_X_eq_monomial {ι : Type*} {k : ℕ} (w : Fin k → ι) :
    (∏ p, X (w p) : MvPolynomial ι ℝ) = monomial (∑ p, Finsupp.single (w p) 1) 1 := by
  rw [monomial_sum_one]
  rfl

open MvPolynomial in
private lemma prod_X_sq_eq_monomial {ι : Type*} {k : ℕ} (v : Fin k → ι) :
    (∏ j, X (v j) ^ 2 : MvPolynomial ι ℝ) = monomial (∑ j, Finsupp.single (v j) 2) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

open MvPolynomial in
/-- The comparison of coefficients in the proof of Proposition 2.4, in abstract form. If
`∑ w, (∏ p, z (w p)) * t w = (∑ i, z i ^ 2) ^ d * c` for all real `z`, where `w` runs over the
words of length `2d` over an alphabet with `d` letters, then the coefficients of `∏ i, z i ^ 2`
on the two sides agree: the sum of `t w` over the words `w` in which every letter occurs exactly
twice is `d! * c`. -/
theorem sum_twofold_of_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : Fintype.card ι = d) (t : (Fin (d + d) → ι) → ℝ) (c : ℝ)
    (h : ∀ z : ι → ℝ, ∑ w : Fin (d + d) → ι, (∏ p, z (w p)) * t w = (∑ i, z i ^ 2) ^ d * c) :
    ∑ w : Fin (d + d) → ι, (if IsTwofold w then t w else 0) = (d.factorial : ℝ) * c := by
  -- the identity of polynomial functions is an identity of polynomials
  have hpoly : (∑ w : Fin (d + d) → ι, C (t w) * ∏ p, X (w p) : MvPolynomial ι ℝ)
      = ∑ v : Fin d → ι, C c * ∏ j, X (v j) ^ 2 := by
    apply MvPolynomial.funext
    intro z
    simp only [map_sum, map_mul, map_prod, map_pow, eval_C, eval_X]
    have hz := h z
    rw [Fintype.sum_pow, Finset.sum_mul] at hz
    calc ∑ w : Fin (d + d) → ι, t w * ∏ p, z (w p)
        = ∑ w : Fin (d + d) → ι, (∏ p, z (w p)) * t w :=
          Finset.sum_congr rfl fun w _ => mul_comm _ _
      _ = ∑ v : Fin d → ι, (∏ j, z (v j) ^ 2) * c := hz
      _ = ∑ v : Fin d → ι, c * ∏ j, z (v j) ^ 2 := Finset.sum_congr rfl fun v _ => mul_comm _ _
  -- the coefficients of the monomial with all exponents equal to `2`
  obtain ⟨m, hm⟩ : ∃ m : ι →₀ ℕ, ∀ i, m i = 2 :=
    ⟨Finsupp.equivFunOnFinite.symm (fun _ => 2), fun i => rfl⟩
  have hc := congrArg (fun P : MvPolynomial ι ℝ => P.coeff m) hpoly
  simp only [coeff_sum, coeff_C_mul, prod_X_eq_monomial, prod_X_sq_eq_monomial,
    coeff_monomial] at hc
  have hL : ∑ w : Fin (d + d) → ι,
      t w * (if ∑ p, Finsupp.single (w p) 1 = m then (1 : ℝ) else 0)
      = ∑ w : Fin (d + d) → ι, (if IsTwofold w then t w else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : IsTwofold w
    · rw [ite_eq_left hw, ite_eq_left ((sum_single_one_eq_iff w m hm).2 hw), mul_one]
    · rw [ite_eq_right hw, ite_eq_right (fun e => hw ((sum_single_one_eq_iff w m hm).1 e)),
        mul_zero]
  have hcard : (d.factorial : ℝ)
      = ∑ v : Fin d → ι, (if ∀ i, #{j | v j = i} = 1 then (1 : ℝ) else 0) := by
    rw [← card_onefold hd, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hR : ∑ v : Fin d → ι, c * (if ∑ j, Finsupp.single (v j) 2 = m then (1 : ℝ) else 0)
      = (d.factorial : ℝ) * c := by
    rw [← Finset.mul_sum, hcard, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ∀ i, #{j | v j = i} = 1
    · rw [ite_eq_left hv, ite_eq_left ((sum_single_two_eq_iff v m hm).2 hv)]
    · rw [ite_eq_right hv, ite_eq_right (fun e => hv ((sum_single_two_eq_iff v m hm).1 e))]
  rw [← hL, hc, hR]

/-! ## Proposition 2.4 -/

/-- The number of twofold walks, as a sum over the twofold words. -/
lemma twofoldWalks_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ZMod 2) → ℝ)
    (d : ℕ) :
    (twofoldWalks g d : ℝ) = ∑ w : Fin (d + d) → ι,
      (if IsTwofold w then (#{u | WalkOK g (List.ofFn w) u} : ℝ) else 0) := by
  unfold twofoldWalks
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : IsTwofold w
  · rw [ite_eq_left hw, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : WalkOK g (List.ofFn w) u
    · simp [hw, hu]
    · simp [hw, hu]
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp [hw]

/-- Step 2 of the proof of Proposition 2.4: the expansion of `tr (Γ B^k)` along the words of
length `k`, with `B = ∑ i, z_i B_i`. -/
lemma trace_Gam_mul_B_pow_expand {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (g : (ι → ZMod 2) → ℝ) (z : ι → ℝ) (k : ℕ) :
    (Gam g * Bmat g z ^ k).trace
      = ∑ w : Fin k → ι, (∏ p, z (w p)) * (Gam g * wprod (Bm g) w).trace := by
  unfold Bmat
  rw [sum_smul_pow_eq, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Step 3 of the proof of Proposition 2.4: the trace along a word is bounded by the number of
vertices from which the walk along the reversed word uses only sensitive edges. (The product
`wprod (Bm g) w` applies the last letter of `w` first.) -/
lemma abs_trace_Gam_mul_wprod_le {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {g : (ι → ZMod 2) → ℝ} (hg : ∀ u, g u = 1 ∨ g u = -1) {k : ℕ} (w : Fin k → ι) :
    |(Gam g * wprod (Bm g) w).trace| ≤ (#{u | WalkOK g (List.ofFn w).reverse u} : ℝ) := by
  have hB : Bm g = fun i => mono (flipMap i) (bcoef g i) := rfl
  rw [wprod_eq_prod_map, hB, prod_map_mono (flipMap (ι := ι)) (bcoef g) (List.ofFn w),
    Gam_mul_mono, trace_mono, Finset.card_filter, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have h1 := abs_lcoef_le g (bcoef g) (abs_bcoef_le g) (List.ofFn w) u
  have h2 : (if WalkOK g (List.ofFn w).reverse u then (1 : ℝ) else 0)
      = ((if WalkOK g (List.ofFn w).reverse u then 1 else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  rw [← h2]
  by_cases hu : u = lpath (flipMap (ι := ι)) (List.ofFn w) u
  · rw [ite_eq_left hu, abs_mul, abs_gcoef hg, one_mul]
    exact h1
  · rw [ite_eq_right hu, abs_zero]
    split_ifs <;> norm_num

/-- Proposition 2.4 of the paper. The cube is `ι → ZMod 2` for a linearly ordered finite type
`ι` with `d` elements; `∑ u, g u * ∏ i, sg (u i)` is `2^d * ĝ([d])`. -/
theorem face_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (g : (ι → ZMod 2) → ℝ) (hg : ∀ u, g u = 1 ∨ g u = -1) {d : ℕ} (hd : Fintype.card ι = d) :
    (d.factorial : ℝ) * |∑ u, g u * ∏ i, sg (u i)| ≤ (twofoldWalks g d : ℝ) := by
  rw [← trace_Gam g]
  -- Lemma 2.2 and the comparison of the coefficients of `∏ i, z i ^ 2`
  have key := sum_twofold_of_eval_eq hd (fun w => (Gam g * wprod (Bm g) w).trace) (Gam g).trace
    (fun z => by rw [← trace_Gam_mul_B_pow_expand, trace_Gam_mul_B_pow hg])
  have h1 : (d.factorial : ℝ) * |(Gam g).trace|
      = |∑ w : Fin (d + d) → ι, if IsTwofold w then (Gam g * wprod (Bm g) w).trace else 0| := by
    rw [key, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg d.factorial : (0 : ℝ) ≤ (d.factorial : ℝ))]
  rw [h1, twofoldWalks_eq_sum]
  calc |∑ w : Fin (d + d) → ι, if IsTwofold w then (Gam g * wprod (Bm g) w).trace else 0|
      ≤ ∑ w : Fin (d + d) → ι, |if IsTwofold w then (Gam g * wprod (Bm g) w).trace else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin (d + d) → ι,
          (if IsTwofold w then (#{u | WalkOK g (List.ofFn w).reverse u} : ℝ) else 0) := by
        -- each trace is bounded by a number of walks
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : IsTwofold w
        · rw [ite_eq_left hw, ite_eq_left hw]
          exact abs_trace_Gam_mul_wprod_le hg w
        · rw [ite_eq_right hw, ite_eq_right hw, abs_zero]
    _ = ∑ w : Fin (d + d) → ι,
          (if IsTwofold w then (#{u | WalkOK g (List.ofFn w) u} : ℝ) else 0) := by
        -- reverse the words
        rw [← sum_rev (fun w : Fin (d + d) → ι =>
          if IsTwofold w then (#{u | WalkOK g (List.ofFn w) u} : ℝ) else 0)]
        refine Finset.sum_congr rfl fun w _ => ?_
        show (if IsTwofold w then (#{u | WalkOK g (List.ofFn w).reverse u} : ℝ) else 0)
          = if IsTwofold (fun j => w j.rev)
              then (#{u | WalkOK g (List.ofFn fun j => w j.rev) u} : ℝ) else 0
        rw [ofFn_rev]
        by_cases hw : IsTwofold w
        · rw [ite_eq_left hw, ite_eq_left ((isTwofold_rev w).2 hw)]
        · rw [ite_eq_right hw, ite_eq_right (fun h => hw ((isTwofold_rev w).1 h))]

end RobustSensitivity
