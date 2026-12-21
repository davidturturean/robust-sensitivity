module

public import Mathlib
public import RobustSensitivity.Cube

@[expose] public section

/-!
# Fourier coefficients on the cube: characters, Parseval's identity, restriction to subcubes

This file contains the Fourier analysis that Section 3 of the paper uses:

* the characters `walsh S` are multiplicative, and `∑ S, walsh S z` vanishes unless `z = 0`;
* Parseval's identity `sum_sq_walshCoeff`, and its corollary `sum_sq_walshCoeff_eq_one` for
  functions with values in `{1, -1}` (Section 1 of the paper);
* Lemma 3.1 of the paper, `expect_subAvg_sq`: for a set `U` of coordinates, the mean square of
  the Fourier coefficient at `U` of the restriction of `f` to the subcubes in the directions `U`
  is the sum of `f̂(S)^2` over the sets `S ⊇ U`.

The subcubes are handled inside the big cube `Fin n → ZMod 2` through its group structure: the
subcube through `x` in the directions `U` is `{x + extZ U u}`, where `extZ U` extends a point of
`{i // i ∈ U} → ZMod 2` by zero.
-/

open Finset
open scoped BigOperators

namespace RobustSensitivity

variable {n : ℕ}

/-! ## The cube as a group -/

lemma cube_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma cube_add_eq_zero_iff {ι : Type*} (x y : ι → ZMod 2) : x + y = 0 ↔ y = x := by
  constructor
  · intro h
    calc y = x + x + y := by rw [cube_add_self, zero_add]
      _ = x + (x + y) := add_assoc _ _ _
      _ = x := by rw [h, add_zero]
  · rintro rfl
    exact cube_add_self y

lemma card_cube (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

lemma card_subcube (U : Finset (Fin n)) :
    Fintype.card ({i // i ∈ U} → ZMod 2) = 2 ^ U.card := by
  simp [ZMod.card]

/-! ## Characters -/

lemma walsh_add (S : Finset (Fin n)) (x y : Fin n → ZMod 2) :
    walsh S (x + y) = walsh S x * walsh S y := by
  simp only [walsh_eq_prod, Pi.add_apply, sg_add, Finset.prod_mul_distrib]

@[simp] lemma walsh_zero (S : Finset (Fin n)) : walsh S 0 = 1 := by
  simp [walsh_eq_prod]

lemma walsh_eq_or (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    walsh S x = 1 ∨ walsh S x = -1 := by
  unfold walsh
  exact neg_one_pow_eq_or ℝ _

lemma walsh_mul_self (S : Finset (Fin n)) (x : Fin n → ZMod 2) : walsh S x * walsh S x = 1 := by
  rcases walsh_eq_or S x with h | h <;> simp [h]

lemma abs_walsh (S : Finset (Fin n)) (x : Fin n → ZMod 2) : |walsh S x| = 1 := by
  rcases walsh_eq_or S x with h | h <;> simp [h]

/-- The value of a character at a unit vector. -/
lemma walsh_single (S : Finset (Fin n)) (i : Fin n) :
    walsh S (Pi.single i 1) = if i ∈ S then -1 else 1 := by
  rw [walsh_eq_prod]
  have h : ∀ j ∈ S, sg ((Pi.single i 1 : Fin n → ZMod 2) j) = if i = j then -1 else 1 := by
    intro j _
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_eq]

/-- The character of a disjoint union is the product of the characters. -/
lemma walsh_union {S T : Finset (Fin n)} (h : Disjoint S T) (x : Fin n → ZMod 2) :
    walsh (S ∪ T) x = walsh S x * walsh T x := by
  simp only [walsh_eq_prod, Finset.prod_union h]

/-- Orthogonality of the characters, summed over the sets: `∑ S, χ_S(z)` is `2^n` at `z = 0` and
vanishes elsewhere. -/
lemma sum_walsh (z : Fin n → ZMod 2) :
    ∑ S : Finset (Fin n), walsh S z = if z = 0 then (2 : ℝ) ^ n else 0 := by
  have h : ∑ S : Finset (Fin n), walsh S z = ∏ i, (1 + sg (z i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ => walsh_eq_prod S z
  rw [h]
  split_ifs with hz
  · subst hz
    simp only [Pi.zero_apply, sg_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (funext hcon)
    have hi1 : z i = 1 := (zmod2_cases (z i)).resolve_left hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi1, sg_one]; norm_num)

/-! ## Fourier coefficients and Parseval's identity -/

lemma walshCoeff_eq_sum_div (h : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n)) :
    walshCoeff h S = (∑ x, h x * walsh S x) / 2 ^ n := by
  unfold walshCoeff
  rw [Fintype.expect_eq_sum_div_card, card_cube]
  push_cast
  rfl

lemma expect_cube_eq_sum_div (h : (Fin n → ZMod 2) → ℝ) :
    𝔼 x, h x = (∑ x, h x) / 2 ^ n := by
  rw [Fintype.expect_eq_sum_div_card, card_cube]
  push_cast
  rfl

/-- Parseval's identity, before normalization. -/
lemma sum_sq_sum_mul_walsh (h : (Fin n → ZMod 2) → ℝ) :
    ∑ S : Finset (Fin n), (∑ x, h x * walsh S x) ^ 2 = 2 ^ n * ∑ x, h x ^ 2 := by
  calc ∑ S : Finset (Fin n), (∑ x, h x * walsh S x) ^ 2
      = ∑ S : Finset (Fin n), ∑ x, ∑ y, h x * h y * walsh S (x + y) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [walsh_add]
        ring
    _ = ∑ x, ∑ y, h x * h y * ∑ S : Finset (Fin n), walsh S (x + y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x, ∑ y, if y = x then h x * h y * 2 ^ n else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [sum_walsh]
        by_cases hxy : y = x
        · rw [ite_eq_left hxy, ite_eq_left ((cube_add_eq_zero_iff x y).2 hxy)]
        · rw [ite_eq_right hxy, ite_eq_right (fun e => hxy ((cube_add_eq_zero_iff x y).1 e)), mul_zero]
    _ = 2 ^ n * ∑ x, h x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
        ring

/-- **Parseval's identity** on the cube: `∑ S, ĥ(S)^2 = 𝔼 x, h(x)^2`. -/
theorem sum_sq_walshCoeff (h : (Fin n → ZMod 2) → ℝ) :
    ∑ S : Finset (Fin n), walshCoeff h S ^ 2 = 𝔼 x, h x ^ 2 := by
  rw [expect_cube_eq_sum_div]
  simp only [walshCoeff_eq_sum_div, div_pow]
  rw [← Finset.sum_div, sum_sq_sum_mul_walsh]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- For a Boolean function, the squares of the Fourier coefficients are the probabilities of a
random set: they add up to `1` (Section 1 of the paper). -/
theorem sum_sq_walshCoeff_eq_one (f : (Fin n → ZMod 2) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), walshCoeff f S ^ 2 = 1 := by
  rw [sum_sq_walshCoeff, expect_cube_eq_sum_div]
  have h1 : ∀ x, f x ^ 2 = 1 := fun x => by rcases hf x with h | h <;> simp [h]
  simp only [h1, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp

/-! ## Extension by zero -/

/-- Extension by zero of a point of the cube on the coordinates in `U` to a point of the big
cube. The subcube through `x` in the directions `U` is the set of the points `x + extZ U u`. -/
def extZ (U : Finset (Fin n)) (u : {i // i ∈ U} → ZMod 2) : Fin n → ZMod 2 :=
  fun i => if h : i ∈ U then u ⟨i, h⟩ else 0

lemma extZ_apply_mem (U : Finset (Fin n)) (u : {i // i ∈ U} → ZMod 2) {i : Fin n} (h : i ∈ U) :
    extZ U u i = u ⟨i, h⟩ := dite_eq_left h

lemma extZ_apply_coe (U : Finset (Fin n)) (u : {i // i ∈ U} → ZMod 2) (i : {i // i ∈ U}) :
    extZ U u i.1 = u i := by
  rw [extZ_apply_mem U u i.2]

lemma extZ_apply_not_mem (U : Finset (Fin n)) (u : {i // i ∈ U} → ZMod 2) {i : Fin n}
    (h : i ∉ U) : extZ U u i = 0 := dite_eq_right h

lemma extZ_add (U : Finset (Fin n)) (u v : {i // i ∈ U} → ZMod 2) :
    extZ U (u + v) = extZ U u + extZ U v := by
  funext i
  by_cases h : i ∈ U
  · rw [Pi.add_apply, extZ_apply_mem U _ h, extZ_apply_mem U _ h, extZ_apply_mem U _ h,
      Pi.add_apply]
  · rw [Pi.add_apply, extZ_apply_not_mem U _ h, extZ_apply_not_mem U _ h,
      extZ_apply_not_mem U _ h, add_zero]

lemma extZ_single (U : Finset (Fin n)) (i : {i // i ∈ U}) :
    extZ U (Pi.single i 1) = Pi.single i.1 1 := by
  funext j
  by_cases h : j ∈ U
  · rw [extZ_apply_mem U _ h]
    by_cases hji : j = i.1
    · subst hji
      simp
    · have hne : (⟨j, h⟩ : {i // i ∈ U}) ≠ i := fun e => hji (congrArg Subtype.val e)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]
  · rw [extZ_apply_not_mem U _ h]
    have hji : j ≠ i.1 := fun e => h (e ▸ i.2)
    rw [Pi.single_eq_of_ne hji]

/-- On the subcube in the directions `U`, the character `χ_U` is the product of all the signs. -/
lemma walsh_extZ_self (U : Finset (Fin n)) (u : {i // i ∈ U} → ZMod 2) :
    walsh U (extZ U u) = ∏ i, sg (u i) := by
  rw [walsh_eq_prod, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun i _ => by rw [extZ_apply_coe]

/-- A character `χ_T` with `T` disjoint from `U` is constant on the subcubes in the directions
`U`; otherwise its sum over such a subcube vanishes. -/
lemma sum_walsh_extZ (T U : Finset (Fin n)) :
    ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u)
      = if Disjoint T U then (2 : ℝ) ^ U.card else 0 := by
  split_ifs with hd
  · have h1 : ∀ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u) = 1 := by
      intro u
      rw [walsh_eq_prod]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [extZ_apply_not_mem U u (Finset.disjoint_left.1 hd hi), sg_zero]
    simp only [h1, Finset.sum_const, Finset.card_univ, card_subcube, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · obtain ⟨i, hiT, hiU⟩ := Finset.not_disjoint_iff.1 hd
    set e : {i // i ∈ U} → ZMod 2 := Pi.single ⟨i, hiU⟩ 1 with he
    have h1 : ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U (u + e))
        = ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u) :=
      Equiv.sum_comp (Equiv.addRight e) (fun u => walsh T (extZ U u))
    have h2 : ∀ u : {i // i ∈ U} → ZMod 2,
        walsh T (extZ U (u + e)) = -walsh T (extZ U u) := by
      intro u
      rw [extZ_add, walsh_add, he, extZ_single, walsh_single, ite_eq_left hiT, mul_neg_one]
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith

/-! ## Restriction to subcubes (Lemma 3.1) -/

/-- `subAvg f U x` is the Fourier coefficient at the full set of coordinates `U` of the
restriction of `f` to the subcube through `x` in the directions `U`: in the notation of the
paper, `\hat{f_{U,y}}(U)` where `y` is the part of `x` outside `U`. (With `χ_U` taken on the big
cube; its values at points of the subcube involve only the coordinates in `U`.) -/
noncomputable def subAvg (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n))
    (x : Fin n → ZMod 2) : ℝ :=
  𝔼 u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u)

lemma subAvg_eq_sum_div (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) (x : Fin n → ZMod 2) :
    subAvg f U x
      = (∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u))
        / 2 ^ U.card := by
  unfold subAvg
  rw [Fintype.expect_eq_sum_div_card, card_subcube]
  push_cast
  rfl

lemma sum_subcube_mul_walsh (f : (Fin n → ZMod 2) → ℝ) (U T : Finset (Fin n)) :
    ∑ x, (∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u)) * walsh T x
      = (∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u)) * ∑ x, f x * walsh U x * walsh T x := by
  calc ∑ x, (∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u)) * walsh T x
      = ∑ x, ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u)
          * (f (x + extZ U u) * walsh U (x + extZ U u) * walsh T (x + extZ U u)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hx : walsh T (extZ U u) * walsh T (x + extZ U u) = walsh T x := by
          rw [walsh_add, mul_comm (walsh T x), ← mul_assoc, walsh_mul_self, one_mul]
        rw [← hx]
        ring
    _ = ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u)
          * ∑ x, f (x + extZ U u) * walsh U (x + extZ U u) * walsh T (x + extZ U u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u)
          * ∑ x, f x * walsh U x * walsh T x := by
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        exact Equiv.sum_comp (Equiv.addRight (extZ U u))
          (fun x => f x * walsh U x * walsh T x)
    _ = (∑ u : {i // i ∈ U} → ZMod 2, walsh T (extZ U u))
          * ∑ x, f x * walsh U x * walsh T x := by
        rw [Finset.sum_mul]

/-- The Fourier coefficients of `x ↦ subAvg f U x`: the coefficient at `T` is `f̂(T ∪ U)` if
`T` is disjoint from `U`, and `0` otherwise. -/
lemma walshCoeff_subAvg (f : (Fin n → ZMod 2) → ℝ) (U T : Finset (Fin n)) :
    walshCoeff (subAvg f U) T = if Disjoint T U then walshCoeff f (T ∪ U) else 0 := by
  rw [walshCoeff_eq_sum_div]
  simp only [subAvg_eq_sum_div]
  have h1 : ∑ x, (∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u))
        / 2 ^ U.card * walsh T x
      = (∑ x, (∑ u : {i // i ∈ U} → ZMod 2, f (x + extZ U u) * walsh U (x + extZ U u))
        * walsh T x) / 2 ^ U.card := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, sum_subcube_mul_walsh, sum_walsh_extZ]
  have h2 : (2 : ℝ) ^ U.card ≠ 0 := by positivity
  split_ifs with hd
  · rw [walshCoeff_eq_sum_div]
    have h3 : ∀ x, f x * walsh U x * walsh T x = f x * walsh (T ∪ U) x := fun x => by
      rw [walsh_union hd]
      ring
    simp only [h3]
    field_simp
  · simp

/-- **Lemma 3.1** of the paper: the mean square over the subcubes in the directions `U` of the
Fourier coefficient at `U` of the restriction of `f` is `∑_{S ⊇ U} f̂(S)^2`. (The average over
`x` in the big cube is the average over `y` of the paper, each subcube being counted `2^|U|`
times.) -/
theorem expect_subAvg_sq (f : (Fin n → ZMod 2) → ℝ) (U : Finset (Fin n)) :
    𝔼 x, subAvg f U x ^ 2
      = ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => U ⊆ S), walshCoeff f S ^ 2 := by
  rw [← sum_sq_walshCoeff]
  simp only [walshCoeff_subAvg]
  have h1 : ∀ T : Finset (Fin n), (if Disjoint T U then walshCoeff f (T ∪ U) else 0) ^ 2
      = if Disjoint T U then walshCoeff f (T ∪ U) ^ 2 else 0 := by
    intro T
    split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun T => T ∪ U) (fun S => S \ U) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_union_right
  · intro S _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.sdiff_disjoint
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.union_sdiff_cancel_right hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.sdiff_union_of_subset hS
  · intro T _
    rfl

end RobustSensitivity
