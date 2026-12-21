module

public import Mathlib
public import RobustSensitivity.Defs
public import RobustSensitivity.Mono
public import RobustSensitivity.Words

@[expose] public section

/-!
# The cube: signs, flips, sensitive edges and walks

Shared basic facts about the cube `ι → ZMod 2` used by all the later files.
-/

set_option linter.unusedSectionVars false

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

/-! ## The sign `(-1)^a` of an element of `ZMod 2` -/

/-- The sign `(-1)^a` of `a ∈ ZMod 2`. -/
def sg (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

@[simp] lemma sg_zero : sg 0 = 1 := by simp [sg]

@[simp] lemma sg_one : sg 1 = -1 := by simp [sg, ZMod.val_one]

lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [one_add_one_zmod2]

lemma sg_add_one (a : ZMod 2) : sg (a + 1) = -sg a := by
  rw [sg_add, sg_one, mul_neg_one]

lemma sg_eq_or (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

lemma sg_mul_self (a : ZMod 2) : sg a * sg a = 1 := by
  rcases sg_eq_or a with h | h <;> simp [h]

lemma abs_sg (a : ZMod 2) : |sg a| = 1 := by
  rcases sg_eq_or a with h | h <;> simp [h]

lemma walsh_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    walsh S x = ∏ i ∈ S, sg (x i) := by
  simp only [walsh, sg]
  rw [Finset.prod_pow_eq_pow_sum]

variable {ι : Type*} [DecidableEq ι]

/-! ## Flips -/

lemma add_single_add_single (u : ι → ZMod 2) (i : ι) :
    u + Pi.single i 1 + Pi.single i 1 = u := by
  rw [add_assoc, ← Pi.single_add, one_add_one_zmod2, Pi.single_zero, add_zero]

lemma add_single_involutive (i : ι) :
    Function.Involutive (fun u : ι → ZMod 2 => u + Pi.single i 1) :=
  fun u => add_single_add_single u i

lemma add_single_comm (u : ι → ZMod 2) (i k : ι) :
    u + Pi.single i 1 + Pi.single k 1 = u + Pi.single k 1 + Pi.single i 1 :=
  add_right_comm _ _ _

/-! ## Sensitive edges -/

/-- The edge `{u, u ⊕ e_i}` of the cube is sensitive for `g`. -/
def Sens (g : (ι → ZMod 2) → ℝ) (u : ι → ZMod 2) (i : ι) : Prop :=
  g (u + Pi.single i 1) ≠ g u

noncomputable instance (g : (ι → ZMod 2) → ℝ) (u : ι → ZMod 2) (i : ι) : Decidable (Sens g u i) :=
  inferInstanceAs (Decidable (g (u + Pi.single i 1) ≠ g u))

lemma sens_add_single (g : (ι → ZMod 2) → ℝ) (u : ι → ZMod 2) (i : ι) :
    Sens g (u + Pi.single i 1) i ↔ Sens g u i := by
  unfold Sens
  rw [add_single_add_single]
  exact ne_comm

lemma sensitivity_eq_card {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    sensitivity f x = #{i : Fin n | Sens f x i} := by
  unfold sensitivity Sens
  congr

/-- For a function with values in `{1, -1}`, the product of the values at the two ends of an
edge is `-1` on a sensitive edge and `1` on an insensitive one. -/
lemma mul_eq_of_sens {g : (ι → ZMod 2) → ℝ} (hg : ∀ u, g u = 1 ∨ g u = -1) (u : ι → ZMod 2)
    (i : ι) : g (u + Pi.single i 1) * g u = if Sens g u i then -1 else 1 := by
  unfold Sens
  rcases hg u with h | h <;> rcases hg (u + Pi.single i 1) with h' | h' <;> simp [h, h'] <;>
    norm_num

/-! ## Walks -/

/-- `WalkOK g l u`: the walk that starts at `u` and flips the coordinates of the list `l` in order
(first the head of the list) runs along sensitive edges of `g` at every step. This is the order
of Definition 2.3 of the paper. -/
def WalkOK (g : (ι → ZMod 2) → ℝ) : List ι → (ι → ZMod 2) → Prop
  | [], _ => True
  | i :: l, u => Sens g u i ∧ WalkOK g l (u + Pi.single i 1)

@[simp] lemma walkOK_nil (g : (ι → ZMod 2) → ℝ) (u : ι → ZMod 2) : WalkOK g [] u := trivial

@[simp] lemma walkOK_cons (g : (ι → ZMod 2) → ℝ) (i : ι) (l : List ι) (u : ι → ZMod 2) :
    WalkOK g (i :: l) u ↔ Sens g u i ∧ WalkOK g l (u + Pi.single i 1) := Iff.rfl

noncomputable instance decWalkOK (g : (ι → ZMod 2) → ℝ) :
    ∀ (l : List ι) (u : ι → ZMod 2), Decidable (WalkOK g l u)
  | [], _ => isTrue trivial
  | i :: l, u =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (Sens g u i)))
      (decWalkOK g l (u + Pi.single i 1))

/-- The sum of the unit vectors `e_i` over the letters `i` of a list: the displacement of a
walk along the list. -/
def stepSum (l : List ι) : ι → ZMod 2 := (l.map fun i => Pi.single i (1 : ZMod 2)).sum

@[simp] lemma stepSum_nil : stepSum ([] : List ι) = 0 := rfl

@[simp] lemma stepSum_cons (i : ι) (l : List ι) :
    stepSum (i :: l) = Pi.single i 1 + stepSum l := by
  simp [stepSum]

lemma stepSum_append (l l' : List ι) : stepSum (l ++ l') = stepSum l + stepSum l' := by
  simp [stepSum]

lemma stepSum_reverse (l : List ι) : stepSum l.reverse = stepSum l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.reverse_cons, stepSum_append, ih, stepSum_cons, stepSum_cons,
      stepSum_nil, add_zero, add_comm]

lemma walkOK_append (g : (ι → ZMod 2) → ℝ) (l l' : List ι) (u : ι → ZMod 2) :
    WalkOK g (l ++ l') u ↔ WalkOK g l u ∧ WalkOK g l' (u + stepSum l) := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    rw [List.cons_append, walkOK_cons, ih, walkOK_cons, stepSum_cons, and_assoc, add_assoc]

lemma walkOK_concat (g : (ι → ZMod 2) → ℝ) (l : List ι) (i : ι) (u : ι → ZMod 2) :
    WalkOK g (l ++ [i]) u ↔ WalkOK g l u ∧ Sens g (u + stepSum l) i := by
  rw [walkOK_append]
  simp

/-! ## Words -/

/-- A word in which every letter occurs an even number of times. -/
def IsEvenWord [Fintype ι] {k : ℕ} (w : Fin k → ι) : Prop := ∀ i, Even #{p | w p = i}

/-- A word in which every letter occurs exactly twice (the set `𝓘_d` of Definition 2.3). -/
def IsTwofold [Fintype ι] {k : ℕ} (w : Fin k → ι) : Prop := ∀ i, #{p | w p = i} = 2

instance [Fintype ι] {k : ℕ} (w : Fin k → ι) : Decidable (IsEvenWord w) := by
  unfold IsEvenWord; infer_instance

instance [Fintype ι] {k : ℕ} (w : Fin k → ι) : Decidable (IsTwofold w) := by
  unfold IsTwofold; infer_instance

lemma IsTwofold.isEvenWord [Fintype ι] {k : ℕ} {w : Fin k → ι} (h : IsTwofold w) :
    IsEvenWord w := fun i => by rw [h i]; exact even_two

lemma stepSum_ofFn_apply {k : ℕ} (w : Fin k → ι) (i : ι) :
    stepSum (List.ofFn w) i = ((#{p | w p = i} : ℕ) : ZMod 2) := by
  simp only [stepSum, List.map_ofFn, List.sum_ofFn, Finset.sum_apply, Function.comp_apply,
    Pi.single_apply]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : w p = i
  · simp [h]
  · have h' : ¬ i = w p := fun e => h e.symm
    simp [h, h']

/-- The displacement of a word is zero exactly when the word is even. -/
lemma stepSum_ofFn_eq_zero_iff [Fintype ι] {k : ℕ} (w : Fin k → ι) :
    stepSum (List.ofFn w) = 0 ↔ IsEvenWord w := by
  constructor
  · intro h i
    have := congrFun h i
    rw [stepSum_ofFn_apply, Pi.zero_apply] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  · intro h
    funext i
    rw [stepSum_ofFn_apply, Pi.zero_apply]
    exact (ZMod.natCast_eq_zero_iff_even).2 (h i)

/-- The number `W(g)` of twofold walks of `g` (Definition 2.3 of the paper): pairs of a vertex
`u` and a word `w` of length `2d`, in which every direction occurs exactly twice, such that the
walk from `u` along `w` uses only sensitive edges of `g`. -/
noncomputable def twofoldWalks [Fintype ι] (g : (ι → ZMod 2) → ℝ) (d : ℕ) : ℕ :=
  #{p : (ι → ZMod 2) × (Fin (d + d) → ι) | IsTwofold p.2 ∧ WalkOK g (List.ofFn p.2) p.1}

/-! ## Monomial matrices on the cube -/

/-- The flip maps of the cube. -/
abbrev flipMap (i : ι) (u : ι → ZMod 2) : ι → ZMod 2 := u + Pi.single i 1

lemma lpath_flip (l : List ι) (u : ι → ZMod 2) :
    lpath (flipMap (ι := ι)) l u = u + stepSum l := by
  induction l with
  | nil => simp
  | cons i l ih => rw [lpath_cons, ih, stepSum_cons, flipMap, add_assoc, add_comm (stepSum l)]

/-- If the coefficients `c i u` vanish off the sensitive edges of `g` and are bounded by `1` in
absolute value, then the coefficient of a product of the monomial matrices is bounded by the
indicator of the walks along sensitive edges (in the order of the reversed list). -/
lemma abs_lcoef_le (g : (ι → ZMod 2) → ℝ) (c : ι → (ι → ZMod 2) → ℝ)
    (hc : ∀ i u, |c i u| ≤ if Sens g u i then 1 else 0) (l : List ι) (u : ι → ZMod 2) :
    |lcoef (flipMap (ι := ι)) c l u| ≤ if WalkOK g l.reverse u then 1 else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [lcoef_cons, abs_mul, List.reverse_cons, lpath_flip]
    have h1 := hc i (u + stepSum l)
    have h2 := ih
    by_cases hw : WalkOK g l.reverse u
    · by_cases hs : Sens g (u + stepSum l) i
      · have : WalkOK g (l.reverse ++ [i]) u := by
          rw [walkOK_concat, stepSum_reverse]; exact ⟨hw, hs⟩
        rw [if_pos this]
        rw [if_pos hs] at h1
        rw [if_pos hw] at h2
        calc |c i (u + stepSum l)| * |lcoef flipMap c l u| ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · rw [if_neg hs] at h1
        have h0 : |c i (u + stepSum l)| = 0 := le_antisymm h1 (abs_nonneg _)
        rw [h0, zero_mul]
        split_ifs <;> norm_num
    · rw [if_neg hw] at h2
      have h0 : |lcoef flipMap c l u| = 0 := le_antisymm h2 (abs_nonneg _)
      rw [h0, mul_zero]
      split_ifs <;> norm_num

/-- For the `0/1` indicator coefficients of the sensitive edges, the coefficient of a product is
the indicator of the walks along sensitive edges (in the order of the reversed list). -/
lemma lcoef_indicator (g : (ι → ZMod 2) → ℝ) (l : List ι) (u : ι → ZMod 2) :
    lcoef (flipMap (ι := ι)) (fun i u => if Sens g u i then (1 : ℝ) else 0) l u
      = if WalkOK g l.reverse u then 1 else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [lcoef_cons, ih, List.reverse_cons, lpath_flip]
    by_cases hw : WalkOK g l.reverse u <;> by_cases hs : Sens g (u + stepSum l) i <;>
      simp [walkOK_concat, stepSum_reverse, hw, hs]

end RobustSensitivity
