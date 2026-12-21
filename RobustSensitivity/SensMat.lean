module

public import Mathlib
public import RobustSensitivity.Cube

@[expose] public section

/-!
# The adjacency matrices of the sensitive edges

`sensMat f i` is the matrix `M_i` of Section 4 of the paper: the adjacency matrix of the
sensitive edges of `f` in direction `i`. The adjacency matrix of the sensitivity graph is
`M = ∑ i, sensMat f i`.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

variable {n : ℕ}

/-- The adjacency matrix `M_i` of the sensitive edges of `f` in direction `i`. -/
noncomputable def sensMat (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  mono (flipMap i) (fun x => if Sens f x i then 1 else 0)

/-- `M_i` is symmetric. -/
lemma sensMat_transpose (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    (sensMat f i)ᵀ = sensMat f i := by
  unfold sensMat
  rw [transpose_mono _ (add_single_involutive i)]
  congr 1
  funext x
  by_cases h : Sens f x i
  · have h' : Sens f (x + Pi.single i 1) i := (sens_add_single f x i).2 h
    simp only [if_pos h, if_pos h']
  · have h' : ¬ Sens f (x + Pi.single i 1) i := fun hh => h ((sens_add_single f x i).1 hh)
    simp only [if_neg h, if_neg h']

/-- `M_i ^ 2` is the diagonal matrix with entry `1` at the points `x` whose edge in direction
`i` is sensitive. -/
lemma sensMat_sq (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    sensMat f i ^ 2 = Matrix.diagonal (fun x => if Sens f x i then (1 : ℝ) else 0) := by
  have hφ : (flipMap i ∘ flipMap i : (Fin n → ZMod 2) → (Fin n → ZMod 2)) = id := by
    funext x
    exact add_single_add_single x i
  rw [pow_two, sensMat, mono_mul_mono, hφ, ← mono_id]
  congr 1
  funext x
  by_cases h : Sens f x i
  · have h' : Sens f (x + Pi.single i 1) i := (sens_add_single f x i).2 h
    simp only [flipMap, if_pos h, if_pos h', mul_one]
  · simp only [if_neg h, mul_zero]

/-- `∑ i, M_i ^ 2` is the diagonal matrix of the sensitivities (Step 2 of the proof of
Proposition 4.2). -/
lemma sum_sensMat_sq (f : (Fin n → ZMod 2) → ℝ) :
    ∑ i, sensMat f i ^ 2 = Matrix.diagonal (fun x => (sensitivity f x : ℝ)) := by
  ext x y
  simp only [sensMat_sq, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    rw [Finset.sum_boole, sensitivity_eq_card]
  · simp [hxy]

lemma trace_sum_sensMat_sq_pow (f : (Fin n → ZMod 2) → ℝ) (d : ℕ) :
    ((∑ i, sensMat f i ^ 2) ^ d).trace = ∑ x, (sensitivity f x : ℝ) ^ d := by
  rw [sum_sensMat_sq, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- A product of the `M_i` along a word, as a monomial matrix. -/
lemma wprod_sensMat (f : (Fin n → ZMod 2) → ℝ) {k : ℕ} (w : Fin k → Fin n) :
    wprod (sensMat f) w
      = mono (fun x => x + stepSum (List.ofFn w))
          (fun x => if WalkOK f (List.ofFn w).reverse x then 1 else 0) := by
  rw [wprod_eq_prod_map]
  have h : sensMat f = fun i => mono (flipMap i) (fun x => if Sens f x i then (1 : ℝ) else 0) := rfl
  rw [h, prod_map_mono]
  congr 1
  · funext x
    exact lpath_flip _ x
  · funext x
    exact lcoef_indicator f _ x

/-- The trace of a product of the `M_i` along a word: zero unless the word is even, and then the
number of starting points from which the walk along the reversed word uses sensitive edges. -/
lemma trace_wprod_sensMat (f : (Fin n → ZMod 2) → ℝ) {k : ℕ} (w : Fin k → Fin n) :
    (wprod (sensMat f) w).trace
      = if IsEvenWord w then (#{x | WalkOK f (List.ofFn w).reverse x} : ℝ) else 0 := by
  rw [wprod_sensMat, trace_mono]
  by_cases hw : IsEvenWord w
  · have h0 : stepSum (List.ofFn w) = 0 := (stepSum_ofFn_eq_zero_iff w).2 hw
    rw [if_pos hw, h0]
    simp only [add_zero, if_true]
    rw [Finset.sum_boole]
  · have h0 : stepSum (List.ofFn w) ≠ 0 := fun h => hw ((stepSum_ofFn_eq_zero_iff w).1 h)
    rw [if_neg hw]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : ¬ x = x + stepSum (List.ofFn w) := fun h => h0 (by simpa using h.symm)
    rw [if_neg hx]

private lemma reverse_ofFn_rev {α : Type*} {k : ℕ} (w : Fin k → α) :
    (List.ofFn fun p : Fin k => w p.rev).reverse = List.ofFn w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [List.length_reverse, List.length_ofFn] at h1
    simp only [Fin.val_rev]
    omega

private lemma isEvenWord_rev {k : ℕ} (w : Fin k → Fin n) :
    IsEvenWord (fun p : Fin k => w p.rev) ↔ IsEvenWord w := by
  have h : ∀ i, #{p : Fin k | w p.rev = i} = #{p : Fin k | w p = i} := by
    intro i
    refine Finset.card_equiv Fin.revPerm fun p => ?_
    simp
  unfold IsEvenWord
  simp only [h]

/-- The trace of a power of the adjacency matrix `M = ∑ i, M_i` of the sensitivity graph counts
the closed walks: pairs of an even word `w` and a starting point `x` such that the walk from `x`
along `w` uses only sensitive edges. -/
lemma trace_sum_sensMat_pow (f : (Fin n → ZMod 2) → ℝ) (k : ℕ) :
    ((∑ i, sensMat f i) ^ k).trace
      = ∑ w : Fin k → Fin n, if IsEvenWord w then (#{x | WalkOK f (List.ofFn w) x} : ℝ) else 0 := by
  rw [sum_pow_eq_sum_wprod, Matrix.trace_sum]
  simp only [trace_wprod_sensMat]
  refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin n))) _ _ fun w => ?_
  have hw : (Fin.revPerm.arrowCongr (Equiv.refl (Fin n))) w = fun p : Fin k => w p.rev := by
    funext p
    simp [Equiv.arrowCongr]
  rw [hw]
  by_cases he : IsEvenWord w
  · have he' : IsEvenWord (fun p : Fin k => w p.rev) := (isEvenWord_rev w).2 he
    rw [if_pos he, if_pos he']
    have hr : (List.ofFn w).reverse = List.ofFn fun p : Fin k => w p.rev := by
      rw [← reverse_ofFn_rev (fun p : Fin k => w p.rev)]
      simp
    rw [hr]
  · have he' : ¬ IsEvenWord (fun p : Fin k => w p.rev) := fun h => he ((isEvenWord_rev w).1 h)
    rw [if_neg he, if_neg he']

end RobustSensitivity
