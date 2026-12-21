module

public import Mathlib
public import RobustSensitivity.Cube
public import RobustSensitivity.SensMat
public import RobustSensitivity.Face
public import RobustSensitivity.Fourier

@[expose] public section

/-!
# Section 3 of the paper: averaging over the subcubes

The result of this file is Proposition 3.2: `d! * 𝔼 binom(Z, d) ≤ tr (M ^ (2d))`, where `tr` is
the normalized trace and `M` the adjacency matrix of the sensitivity graph.

The proof follows the three steps of the paper. The subcubes of dimension `d` are indexed by a
set `U` of `d` coordinates and a point `x` of the big cube (each subcube is counted `2^d` times,
once for each of its points); the restriction of `f` to the subcube through `x` is
`restr f U x`, a function on the cube `{i // i ∈ U} → ZMod 2`.

* Step 1 (`binomMoment_eq_sum_subAvg`): the binomial moment is the sum over `U` of the mean
  square of the top Fourier coefficient of the restrictions (Lemma 3.1, `expect_subAvg_sq`).
* Step 2 (`factorial_mul_subAvg_sq_le`): Proposition 2.4 on each subcube.
* Step 3 (`twofoldWalks_restr`, `sum_subWalks_le`): the twofold walks of the restrictions are
  closed walks in the sensitivity graph of `f`, and different subcubes give different walks.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

variable {n : ℕ}

/-! ## Step 1: the binomial moment as a sum over subcubes -/

/-- A set `S` contains `binom(|S|, d)` subsets of size `d`. -/
lemma choose_card_eq_sum (S : Finset (Fin n)) (d : ℕ) :
    (S.card.choose d : ℝ)
      = ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, if U ⊆ S then (1 : ℝ) else 0 := by
  have h : ((univ : Finset (Fin n)).powersetCard d).filter (fun U => U ⊆ S)
      = S.powersetCard d := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [Finset.sum_boole, h, Finset.card_powersetCard]

lemma sum_mul_choose_card (a : Finset (Fin n) → ℝ) (d : ℕ) :
    ∑ S : Finset (Fin n), a S * (S.card.choose d : ℝ)
      = ∑ U ∈ (univ : Finset (Fin n)).powersetCard d,
          ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => U ⊆ S), a S := by
  simp only [choose_card_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

/-- Step 1 of the proof of Proposition 3.2: `𝔼 binom(Z, d) = ∑_{|U| = d} 𝔼 \hat{f_{U,y}}(U)^2`,
with the expectation written as a sum over the big cube divided by `2^n`. -/
lemma binomMoment_eq_sum_subAvg (f : (Fin n → ZMod 2) → ℝ) (d : ℕ) :
    ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
      = (∑ U ∈ (univ : Finset (Fin n)).powersetCard d, ∑ x, subAvg f U x ^ 2) / 2 ^ n := by
  have h := sum_mul_choose_card (fun S => walshCoeff f S ^ 2) d
  beta_reduce at h
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← expect_subAvg_sq, expect_cube_eq_sum_div]

/-! ## Step 2: Proposition 2.4 on each subcube -/

/-- The restriction of `f` to the subcube through `x` in the directions `U`, as a function on
the cube `{i // i ∈ U} → ZMod 2`: the function `f_{U,y}` of the paper, where `y` is the part of
`x` outside `U` (and the origin of the subcube is moved to `x`). -/
def restr (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2) :
    ({i // i ∈ U} → ZMod 2) → ℝ :=
  fun u => f (x + extZ U u)

lemma restr_apply (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2)
    (u : {i // i ∈ U} → ZMod 2) : restr f U x u = f (x + extZ U u) := rfl

lemma sum_subcube_one (U : Finset (Fin n)) :
    ∑ _u : {i // i ∈ U} → ZMod 2, (1 : ℝ) = 2 ^ U.card := by
  simp only [Finset.sum_const, Finset.card_univ, card_subcube, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- `subAvg f U x` is, up to the sign `χ_U(x)`, the top Fourier coefficient of `restr f U x`. -/
lemma subAvg_eq_walsh_mul (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2) :
    subAvg f U x
      = walsh U x * (∑ u : {i // i ∈ U} → ZMod 2, restr f U x u * ∏ i, sg (u i))
        / 2 ^ U.card := by
  rw [subAvg_eq_sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [walsh_add, walsh_extZ_self, restr_apply]
  ring

lemma abs_subAvg_le_one (f : (Fin n → ZMod 2) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (U : Finset (Fin n)) (x : Fin n → ZMod 2) : |subAvg f U x| ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ U.card := by positivity
  rw [subAvg_eq_sum_div, abs_div, abs_of_pos h2, div_le_one h2]
  calc |∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u)|
      ≤ ∑ u : {i // i ∈ U} → ZMod 2, |f (x + extZ U u) * walsh U (x + extZ U u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _u : {i // i ∈ U} → ZMod 2, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [abs_mul, abs_walsh, mul_one]
        rcases hf (x + extZ U u) with h | h <;> simp [h]
    _ = 2 ^ U.card := sum_subcube_one U

/-- Step 2 of the proof of Proposition 3.2: `d! \hat{f_{U,y}}(U)^2 ≤ 2^{-d} W(f_{U,y})`. -/
lemma factorial_mul_subAvg_sq_le (f : (Fin n → ZMod 2) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    {d : ℕ} (U : Finset (Fin n)) (hU : U.card = d) (x : Fin n → ZMod 2) :
    (d.factorial : ℝ) * subAvg f U x ^ 2 ≤ (twofoldWalks (restr f U x) d : ℝ) / 2 ^ d := by
  have h0 : 0 ≤ |subAvg f U x| := abs_nonneg _
  have h1 : subAvg f U x ^ 2 ≤ |subAvg f U x| := by
    have hle := abs_subAvg_le_one f hf U x
    rw [← sq_abs]
    nlinarith
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h2 : |subAvg f U x|
      = |∑ u : {i // i ∈ U} → ZMod 2, restr f U x u * ∏ i, sg (u i)| / 2 ^ d := by
    rw [subAvg_eq_walsh_mul, abs_div, abs_mul, abs_walsh, one_mul, hU, abs_of_pos h2d]
  have h3 := face_bound (restr f U x) (fun u => hf _) (d := d)
    (by rw [Fintype.card_coe, hU])
  calc (d.factorial : ℝ) * subAvg f U x ^ 2
      ≤ (d.factorial : ℝ) * |subAvg f U x| :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((d.factorial : ℝ) * |∑ u : {i // i ∈ U} → ZMod 2, restr f U x u * ∏ i, sg (u i)|)
          / 2 ^ d := by
        rw [h2, mul_div_assoc]
    _ ≤ (twofoldWalks (restr f U x) d : ℝ) / 2 ^ d :=
        div_le_div_of_nonneg_right h3 h2d.le

/-! ## Step 3: twofold walks of the restrictions are closed walks of `f` -/

/-- An edge of the subcube is sensitive for the restriction exactly when it is sensitive for
`f`. -/
lemma sens_restr (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2)
    (u : {i // i ∈ U} → ZMod 2) (i : {i // i ∈ U}) :
    Sens (restr f U x) u i ↔ Sens f (x + extZ U u) i.1 := by
  unfold Sens
  rw [restr_apply, restr_apply, extZ_add, extZ_single, add_assoc]

/-- A walk in the subcube runs along sensitive edges of the restriction exactly when the same
walk in the big cube runs along sensitive edges of `f`. -/
lemma walkOK_restr (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2)
    (l : List {i // i ∈ U}) (u : {i // i ∈ U} → ZMod 2) :
    WalkOK (restr f U x) l u ↔ WalkOK f (l.map Subtype.val) (x + extZ U u) := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, walkOK_cons, walkOK_cons, sens_restr, ih, extZ_add, extZ_single,
      add_assoc]

/-- The number of words of length `2d` in the letters of `U`, with every letter used exactly
twice, along which the walk from `x` in the big cube uses only sensitive edges of `f`. -/
noncomputable def subWalks (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (d : ℕ)
    (x : Fin n → ZMod 2) : ℕ :=
  #{w : Fin (d + d) → {i // i ∈ U} | IsTwofold w ∧ WalkOK f (List.ofFn fun p => (w p).1) x}

/-- The twofold walks of the restriction to the subcube through `x`, sorted by their starting
point `x + extZ U u`. -/
lemma twofoldWalks_restr (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (d : ℕ)
    (x : Fin n → ZMod 2) :
    twofoldWalks (restr f U x) d
      = ∑ u : {i // i ∈ U} → ZMod 2, subWalks f U d (x + extZ U u) := by
  unfold twofoldWalks subWalks
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine if_congr ?_ rfl rfl
  rw [walkOK_restr, List.map_ofFn]
  rfl

/-- Summed over the big cube, every starting point is counted once for each point of its
subcube. -/
lemma sum_twofoldWalks_restr (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (d : ℕ) :
    ∑ x, twofoldWalks (restr f U x) d = 2 ^ U.card * ∑ x, subWalks f U d x := by
  simp only [twofoldWalks_restr]
  rw [Finset.sum_comm]
  have h : ∀ u : {i // i ∈ U} → ZMod 2,
      ∑ x, subWalks f U d (x + extZ U u) = ∑ x, subWalks f U d x :=
    fun u => Equiv.sum_comp (Equiv.addRight (extZ U u)) (fun x => subWalks f U d x)
  simp only [h, Finset.sum_const, Finset.card_univ, card_subcube, smul_eq_mul]

/-- Steps 2 and 3 for one set `U`, summed over the big cube. -/
lemma sum_factorial_mul_subAvg_sq_le (f : (Fin n → ZMod 2) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) {d : ℕ} (U : Finset (Fin n)) (hU : U.card = d) :
    ∑ x, (d.factorial : ℝ) * subAvg f U x ^ 2 ≤ ∑ x, (subWalks f U d x : ℝ) := by
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  calc ∑ x, (d.factorial : ℝ) * subAvg f U x ^ 2
      ≤ ∑ x, (twofoldWalks (restr f U x) d : ℝ) / 2 ^ d :=
        Finset.sum_le_sum fun x _ => factorial_mul_subAvg_sq_le f hf U hU x
    _ = ((∑ x, twofoldWalks (restr f U x) d : ℕ) : ℝ) / 2 ^ d := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ = ∑ x, (subWalks f U d x : ℝ) := by
        rw [sum_twofoldWalks_restr, hU]
        push_cast
        field_simp

/-- In a word over `U` in which every letter of `U` occurs exactly twice, read as a word over
`Fin n`, every letter occurs an even number of times. -/
lemma isEvenWord_val (U : Finset (Fin n)) {k : ℕ} (w : Fin k → {i // i ∈ U})
    (hw : IsTwofold w) : IsEvenWord (fun p => (w p).1) := by
  intro i
  show Even #((univ : Finset (Fin k)).filter fun p => (w p).1 = i)
  by_cases hi : i ∈ U
  · have h : ((univ : Finset (Fin k)).filter fun p => (w p).1 = i)
        = (univ : Finset (Fin k)).filter fun p => w p = ⟨i, hi⟩ := by
      refine Finset.filter_congr fun p _ => ?_
      rw [Subtype.ext_iff]
    rw [h, hw ⟨i, hi⟩]
    exact even_two
  · have h : ((univ : Finset (Fin k)).filter fun p => (w p).1 = i) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun p _ hp => hi (hp ▸ (w p).2)
    rw [h, Finset.card_empty]
    exact Even.zero

/-- A word over `U` in which every letter of `U` occurs exactly twice determines `U`: it is the
set of its letters. -/
lemma image_val_of_isTwofold (U : Finset (Fin n)) {k : ℕ} (w : Fin k → {i // i ∈ U})
    (hw : IsTwofold w) : (univ : Finset (Fin k)).image (fun p => (w p).1) = U := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact (w p).2
  · intro hi
    have h2 : #((univ : Finset (Fin k)).filter fun p => w p = ⟨i, hi⟩) = 2 := hw ⟨i, hi⟩
    have hpos : 0 < #((univ : Finset (Fin k)).filter fun p => w p = ⟨i, hi⟩) := by
      rw [h2]
      norm_num
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
    exact ⟨p, congrArg Subtype.val (Finset.mem_filter.1 hp).2⟩

/-- For a fixed set `U` and starting point `x`, reading a word over `U` as a word over `Fin n`
is an injection from the twofold walks into the closed walks whose set of letters is `U`. -/
lemma subWalks_le (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (d : ℕ)
    (x : Fin n → ZMod 2) :
    subWalks f U d x
      ≤ #{v : Fin (d + d) → Fin n |
          (univ : Finset (Fin (d + d))).image v = U
            ∧ (IsEvenWord v ∧ WalkOK f (List.ofFn v) x)} := by
  unfold subWalks
  refine Finset.card_le_card_of_injOn (fun w p => (w p).1) ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨image_val_of_isTwofold U w hw.1, isEvenWord_val U w hw.1, hw.2⟩
  · intro w _ w' _ h
    funext p
    exact Subtype.ext (congrFun h p)

/-- Step 3 of the proof of Proposition 3.2, for a fixed starting point: the twofold walks from
`x` in the subcubes of dimension `d` through `x` inject into the closed walks of length `2d`
from `x` in the sensitivity graph, because a walk determines the set `U` of its directions. -/
lemma sum_subWalks_le (f : (Fin n → ZMod 2) → ℝ) (d : ℕ) (x : Fin n → ZMod 2) :
    ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, subWalks f U d x
      ≤ #{v : Fin (d + d) → Fin n | IsEvenWord v ∧ WalkOK f (List.ofFn v) x} := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin (d + d) → Fin n)).filter
      fun v => IsEvenWord v ∧ WalkOK f (List.ofFn v) x)
    (f := fun v : Fin (d + d) → Fin n => (univ : Finset (Fin (d + d))).image v)
    (t := (univ : Finset (Finset (Fin n)))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  calc ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, subWalks f U d x
      ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard d,
          #{v : Fin (d + d) → Fin n |
            (univ : Finset (Fin (d + d))).image v = U
              ∧ (IsEvenWord v ∧ WalkOK f (List.ofFn v) x)} :=
        Finset.sum_le_sum fun U _ => subWalks_le f U d x
    _ ≤ ∑ U : Finset (Fin n),
          #{v : Fin (d + d) → Fin n |
            (univ : Finset (Fin (d + d))).image v = U
              ∧ (IsEvenWord v ∧ WalkOK f (List.ofFn v) x)} :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = #{v : Fin (d + d) → Fin n | IsEvenWord v ∧ WalkOK f (List.ofFn v) x} := by
        rw [hfib]
        refine Finset.sum_congr rfl fun U _ => ?_
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto

/-! ## The trace counts the closed walks by their starting point -/

lemma trace_pow_eq_sum_card (f : (Fin n → ZMod 2) → ℝ) (k : ℕ) :
    ((∑ i, sensMat f i) ^ k).trace
      = ∑ x, (#{w : Fin k → Fin n | IsEvenWord w ∧ WalkOK f (List.ofFn w) x} : ℝ) := by
  rw [trace_sum_sensMat_pow]
  have h : ∀ w : Fin k → Fin n,
      (if IsEvenWord w then (#{x | WalkOK f (List.ofFn w) x} : ℝ) else 0)
        = ∑ x, if IsEvenWord w ∧ WalkOK f (List.ofFn w) x then (1 : ℝ) else 0 := by
    intro w
    by_cases hw : IsEvenWord w
    · rw [ite_eq_left hw, ← Finset.sum_boole]
      simp only [hw, true_and]
    · rw [ite_eq_right hw]
      simp [hw]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_boole]

/-! ## Proposition 3.2 -/

/-- Proposition 3.2 of the paper. `∑ S, walshCoeff f S ^ 2 * binom(|S|, d)` is `𝔼 binom(Z, d)`,
and the trace divided by `2^n` is the normalized trace. -/
theorem factorial_mul_binomMoment_le {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) {d : ℕ} (hd : 1 ≤ d) :
    (d.factorial : ℝ) * ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
      ≤ ((∑ i, sensMat f i) ^ (d + d)).trace / 2 ^ n := by
  rw [binomMoment_eq_sum_subAvg, trace_pow_eq_sum_card, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc (d.factorial : ℝ) * ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, ∑ x, subAvg f U x ^ 2
      = ∑ U ∈ (univ : Finset (Fin n)).powersetCard d,
          ∑ x, (d.factorial : ℝ) * subAvg f U x ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ => Finset.mul_sum _ _ _
    _ ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, ∑ x, (subWalks f U d x : ℝ) :=
        Finset.sum_le_sum fun U hU =>
          sum_factorial_mul_subAvg_sq_le f hf U (Finset.mem_powersetCard.1 hU).2
    _ = ∑ x, ((∑ U ∈ (univ : Finset (Fin n)).powersetCard d, subWalks f U d x : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Nat.cast_sum _ _).symm
    _ ≤ ∑ x, (#{w : Fin (d + d) → Fin n | IsEvenWord w ∧ WalkOK f (List.ofFn w) x} : ℝ) :=
        Finset.sum_le_sum fun x _ => Nat.cast_le.2 (sum_subWalks_le f d x)

end RobustSensitivity
