module

public import Mathlib
public import RobustSensitivity.PairingDefs

@[expose] public section

/-!
# The reflection inequality for pairings

For a pairing `σ` of the positions `Fin (d + d)` we define its left and right reflections
`reflL σ`, `reflR σ` and prove `pairSum A σ ^ 2 ≤ pairSum A (reflL σ) * pairSum A (reflR σ)`,
with both factors nonnegative. The proof is the Cauchy–Schwarz inequality.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

/-! ## An abstract Cauchy–Schwarz inequality -/

section AbstractCS

variable {X Y J K E : Type*} [Fintype X] [Fintype Y] [Fintype J] [Fintype K] [DecidableEq K]
  [Fintype E]

lemma gram_sum_eq (a : X → J → ℝ) (b : Y → J → ℝ) :
    ∑ x, ∑ y, ∑ j, a x j * b y j = ∑ j, (∑ x, a x j) * (∑ y, b y j) := by
  calc ∑ x, ∑ y, ∑ j, a x j * b y j
      = ∑ x, ∑ j, ∑ y, a x j * b y j := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, a x j * b y j := Finset.sum_comm
    _ = ∑ j, (∑ x, a x j) * (∑ y, b y j) :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul_sum _ _ _ _).symm

lemma gram_cs (a : X → J → ℝ) (b : Y → J → ℝ) :
    (∑ x, ∑ y, ∑ j, a x j * b y j) ^ 2
      ≤ (∑ x, ∑ x', ∑ j, a x j * a x' j) * (∑ y, ∑ y', ∑ j, b y j * b y' j) := by
  rw [gram_sum_eq, gram_sum_eq, gram_sum_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ∑ x, a x j) (fun j => ∑ y, b y j)
  calc (∑ j, (∑ x, a x j) * (∑ y, b y j)) ^ 2
      ≤ (∑ j, (∑ x, a x j) ^ 2) * (∑ j, (∑ y, b y j) ^ 2) := h
    _ = (∑ j, (∑ x, a x j) * (∑ x, a x j)) * (∑ j, (∑ y, b y j) * (∑ y, b y j)) := by
        simp only [pow_two]

lemma gram_nonneg (a : X → J → ℝ) : 0 ≤ ∑ x, ∑ x', ∑ j, a x j * a x' j := by
  rw [gram_sum_eq]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

omit [Fintype X] [Fintype Y] in
lemma fiber_gram (f : X → K) (g : Y → K) (F : X → E → ℝ) (G : Y → E → ℝ) (x : X) (y : Y) :
    ∑ j : K × E, (if f x = j.1 then F x j.2 else 0) * (if g y = j.1 then G y j.2 else 0)
      = if f x = g y then ∑ e, F x e * G y e else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (f x)]
  · by_cases h : f x = g y
    · have h' : g y = f x := h.symm
      rw [ite_eq_left h]
      simp [h']
    · have h' : ¬ g y = f x := fun h'' => h h''.symm
      rw [ite_eq_right h]
      simp [h']
  · intro κ _ hκ
    have h' : ¬ f x = κ := fun h => hκ h.symm
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Cauchy–Schwarz for sums over the fibres of two maps into a common type. -/
theorem cs_fiber (f : X → K) (g : Y → K) (F : X → E → ℝ) (G : Y → E → ℝ) :
    (∑ x, ∑ y, if f x = g y then ∑ e, F x e * G y e else 0) ^ 2
      ≤ (∑ x, ∑ x', if f x = f x' then ∑ e, F x e * F x' e else 0)
        * (∑ y, ∑ y', if g y = g y' then ∑ e, G y e * G y' e else 0) := by
  have h := gram_cs (fun x (j : K × E) => if f x = j.1 then F x j.2 else 0)
    (fun y (j : K × E) => if g y = j.1 then G y j.2 else 0)
  simp only [fiber_gram] at h
  exact h

theorem fiber_nonneg (f : X → K) (F : X → E → ℝ) :
    0 ≤ ∑ x, ∑ x', if f x = f x' then ∑ e, F x e * F x' e else 0 := by
  have h := gram_nonneg (fun x (j : K × E) => if f x = j.1 then F x j.2 else 0)
  simp only [fiber_gram] at h
  exact h

end AbstractCS

/-! ## Splitting a word of length `d + d` into its left half and its mirrored right half -/

section Split

variable {ι : Type*} {d : ℕ}

/-- Fold a position of `Fin (d + d)` onto `Fin d`: a left position `p < d` goes to `p`, a right
position goes to its mirror image `d + d - 1 - p`. -/
def fold (p : Fin (d + d)) : Fin d :=
  if h : p.val < d then ⟨p.val, h⟩ else ⟨d + d - 1 - p.val, by have := p.isLt; omega⟩

lemma fold_val_of_lt {p : Fin (d + d)} (h : p.val < d) : (fold p).val = p.val := by
  simp [fold, h]

lemma fold_val_of_ge {p : Fin (d + d)} (h : d ≤ p.val) : (fold p).val = d + d - 1 - p.val := by
  have h' : ¬ p.val < d := Nat.not_lt.mpr h
  simp [fold, h']

lemma rev_lt_iff (p : Fin (d + d)) : p.rev.val < d ↔ d ≤ p.val := by
  have := p.isLt
  rw [Fin.val_rev]; omega

lemma le_rev_iff (p : Fin (d + d)) : d ≤ p.rev.val ↔ p.val < d := by
  have := p.isLt
  rw [Fin.val_rev]; omega

lemma fold_rev (p : Fin (d + d)) : fold p.rev = fold p := by
  have := p.isLt
  apply Fin.ext
  by_cases h : p.val < d
  · rw [fold_val_of_lt h, fold_val_of_ge ((le_rev_iff p).mpr h), Fin.val_rev]; omega
  · have h' : d ≤ p.val := Nat.le_of_not_lt h
    rw [fold_val_of_ge h', fold_val_of_lt ((rev_lt_iff p).mpr h'), Fin.val_rev]; omega

/-- The word on `Fin (d + d)` with left half `u` and with right half `v` read backwards. -/
def join (u v : Fin d → ι) (p : Fin (d + d)) : ι :=
  if p.val < d then u (fold p) else v (fold p)

lemma join_of_lt (u v : Fin d → ι) {p : Fin (d + d)} (h : p.val < d) :
    join u v p = u (fold p) := by
  simp [join, h]

lemma join_of_ge (u v : Fin d → ι) {p : Fin (d + d)} (h : d ≤ p.val) :
    join u v p = v (fold p) := by
  have h' : ¬ p.val < d := Nat.not_lt.mpr h
  simp [join, h']

/-- `u` is constant on the pairs of `σ` inside the left half. -/
def IntL (σ : Fin (d + d) → Fin (d + d)) (u : Fin d → ι) : Prop :=
  ∀ p : Fin (d + d), p.val < d → (σ p).val < d → u (fold (σ p)) = u (fold p)

/-- `v` is constant on the (mirrored) pairs of `σ` inside the right half. -/
def IntR (σ : Fin (d + d) → Fin (d + d)) (v : Fin d → ι) : Prop :=
  ∀ p : Fin (d + d), d ≤ p.val → d ≤ (σ p).val → v (fold (σ p)) = v (fold p)

instance [DecidableEq ι] (σ : Fin (d + d) → Fin (d + d)) (u : Fin d → ι) :
    Decidable (IntL σ u) := by
  unfold IntL; infer_instance

instance [DecidableEq ι] (σ : Fin (d + d) → Fin (d + d)) (v : Fin d → ι) :
    Decidable (IntR σ v) := by
  unfold IntR; infer_instance

/-- The letters of `u` at the left positions whose partner is in the right half. -/
def keyL (σ : Fin (d + d) → Fin (d + d)) (u : Fin d → ι) : Fin (d + d) → Option ι :=
  fun p => if p.val < d ∧ d ≤ (σ p).val then some (u (fold p)) else none

/-- The letters of `v` at the partners of the left positions whose partner is in the right
half. -/
def keyR (σ : Fin (d + d) → Fin (d + d)) (v : Fin d → ι) : Fin (d + d) → Option ι :=
  fun p => if p.val < d ∧ d ≤ (σ p).val then some (v (fold (σ p))) else none

lemma keyL_eq_keyR_iff (σ : Fin (d + d) → Fin (d + d)) (u v : Fin d → ι) :
    keyL σ u = keyR σ v ↔
      ∀ p : Fin (d + d), p.val < d → d ≤ (σ p).val → u (fold p) = v (fold (σ p)) := by
  constructor
  · intro h p hp hq
    have h1 := congrFun h p
    simp only [keyL, keyR] at h1
    rw [ite_eq_left ⟨hp, hq⟩, ite_eq_left ⟨hp, hq⟩] at h1
    exact Option.some.inj h1
  · intro h
    funext p
    simp only [keyL, keyR]
    by_cases hc : p.val < d ∧ d ≤ (σ p).val
    · rw [ite_eq_left hc, ite_eq_left hc, h p hc.1 hc.2]
    · rw [ite_eq_right hc, ite_eq_right hc]

lemma keyL_eq_keyL_iff (σ : Fin (d + d) → Fin (d + d)) (u u' : Fin d → ι) :
    keyL σ u = keyL σ u' ↔
      ∀ p : Fin (d + d), p.val < d → d ≤ (σ p).val → u (fold p) = u' (fold p) := by
  constructor
  · intro h p hp hq
    have h1 := congrFun h p
    simp only [keyL] at h1
    rw [ite_eq_left ⟨hp, hq⟩, ite_eq_left ⟨hp, hq⟩] at h1
    exact Option.some.inj h1
  · intro h
    funext p
    simp only [keyL]
    by_cases hc : p.val < d ∧ d ≤ (σ p).val
    · rw [ite_eq_left hc, ite_eq_left hc, h p hc.1 hc.2]
    · rw [ite_eq_right hc, ite_eq_right hc]

lemma keyR_eq_keyR_iff (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ (σ p) = p)
    (v v' : Fin d → ι) :
    keyR σ v = keyR σ v' ↔
      ∀ q : Fin (d + d), d ≤ q.val → (σ q).val < d → v (fold q) = v' (fold q) := by
  constructor
  · intro h q hq hp
    have h1 := congrFun h (σ q)
    simp only [keyR] at h1
    have hc : (σ q).val < d ∧ d ≤ (σ (σ q)).val := ⟨hp, by rw [hσ]; exact hq⟩
    rw [ite_eq_left hc, ite_eq_left hc, hσ] at h1
    exact Option.some.inj h1
  · intro h
    funext p
    simp only [keyR]
    by_cases hc : p.val < d ∧ d ≤ (σ p).val
    · rw [ite_eq_left hc, ite_eq_left hc, h (σ p) hc.2 (by rw [hσ]; exact hc.1)]
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- Compatibility of a joined word with an involution, in terms of its two halves. -/
lemma compat_join_iff (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ (σ p) = p)
    (u v : Fin d → ι) :
    Compat σ (join u v) ↔ IntL σ u ∧ IntR σ v ∧ keyL σ u = keyR σ v := by
  rw [keyL_eq_keyR_iff]
  constructor
  · intro h
    refine ⟨fun p hp hq => ?_, fun p hp hq => ?_, fun p hp hq => ?_⟩
    · have h1 := h p
      rwa [join_of_lt u v hq, join_of_lt u v hp] at h1
    · have h1 := h p
      rwa [join_of_ge u v hq, join_of_ge u v hp] at h1
    · have h1 := h p
      rw [join_of_ge u v hq, join_of_lt u v hp] at h1
      exact h1.symm
  · rintro ⟨h1, h2, h3⟩ p
    by_cases hp : p.val < d <;> by_cases hq : (σ p).val < d
    · rw [join_of_lt u v hq, join_of_lt u v hp]
      exact h1 p hp hq
    · rw [join_of_ge u v (Nat.le_of_not_lt hq), join_of_lt u v hp]
      exact (h3 p hp (Nat.le_of_not_lt hq)).symm
    · rw [join_of_lt u v hq, join_of_ge u v (Nat.le_of_not_lt hp)]
      have h4 := h3 (σ p) hq (by rw [hσ]; exact Nat.le_of_not_lt hp)
      rwa [hσ] at h4
    · rw [join_of_ge u v (Nat.le_of_not_lt hq), join_of_ge u v (Nat.le_of_not_lt hp)]
      exact h2 p (Nat.le_of_not_lt hp) (Nat.le_of_not_lt hq)

/-! ## The two reflections of a pairing -/

lemma rev_ne (p : Fin (d + d)) : p.rev ≠ p := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_rev] at h1
  have := p.isLt
  omega

/-- The left reflection: keep the pairs inside the left half, copy them by the mirror into the
right half, and pair every other position with its mirror image. -/
def reflL (σ : Fin (d + d) → Fin (d + d)) (p : Fin (d + d)) : Fin (d + d) :=
  if p.val < d then (if (σ p).val < d then σ p else p.rev)
  else (if (σ p.rev).val < d then (σ p.rev).rev else p.rev)

/-- The right reflection: the same with the two halves exchanged. -/
def reflR (σ : Fin (d + d) → Fin (d + d)) (p : Fin (d + d)) : Fin (d + d) :=
  if d ≤ p.val then (if d ≤ (σ p).val then σ p else p.rev)
  else (if d ≤ (σ p.rev).val then (σ p.rev).rev else p.rev)

lemma reflL_of_lt_lt (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : p.val < d)
    (hq : (σ p).val < d) : reflL σ p = σ p := by
  unfold reflL; rw [ite_eq_left hp, ite_eq_left hq]

lemma reflL_of_lt_ge (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : p.val < d)
    (hq : d ≤ (σ p).val) : reflL σ p = p.rev := by
  unfold reflL; rw [ite_eq_left hp, ite_eq_right (Nat.not_lt.mpr hq)]

lemma reflL_of_ge_lt (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : d ≤ p.val)
    (hq : (σ p.rev).val < d) : reflL σ p = (σ p.rev).rev := by
  unfold reflL; rw [ite_eq_right (Nat.not_lt.mpr hp), ite_eq_left hq]

lemma reflL_of_ge_ge (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : d ≤ p.val)
    (hq : d ≤ (σ p.rev).val) : reflL σ p = p.rev := by
  unfold reflL; rw [ite_eq_right (Nat.not_lt.mpr hp), ite_eq_right (Nat.not_lt.mpr hq)]

lemma reflR_of_ge_ge (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : d ≤ p.val)
    (hq : d ≤ (σ p).val) : reflR σ p = σ p := by
  unfold reflR; rw [ite_eq_left hp, ite_eq_left hq]

lemma reflR_of_ge_lt (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : d ≤ p.val)
    (hq : (σ p).val < d) : reflR σ p = p.rev := by
  unfold reflR; rw [ite_eq_left hp, ite_eq_right (Nat.not_le.mpr hq)]

lemma reflR_of_lt_ge (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : p.val < d)
    (hq : d ≤ (σ p.rev).val) : reflR σ p = (σ p.rev).rev := by
  unfold reflR; rw [ite_eq_right (Nat.not_le.mpr hp), ite_eq_left hq]

lemma reflR_of_lt_lt (σ : Fin (d + d) → Fin (d + d)) {p : Fin (d + d)} (hp : p.val < d)
    (hq : (σ p.rev).val < d) : reflR σ p = p.rev := by
  unfold reflR; rw [ite_eq_right (Nat.not_le.mpr hp), ite_eq_right (Nat.not_le.mpr hq)]

lemma reflL_invol (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ (σ p) = p) (p : Fin (d + d)) :
    reflL σ (reflL σ p) = p := by
  by_cases hp : p.val < d
  · by_cases hq : (σ p).val < d
    · rw [reflL_of_lt_lt σ hp hq, reflL_of_lt_lt σ hq (by rw [hσ]; exact hp), hσ]
    · have hq' := Nat.le_of_not_lt hq
      rw [reflL_of_lt_ge σ hp hq',
        reflL_of_ge_ge σ ((le_rev_iff p).mpr hp) (by rw [Fin.rev_rev]; exact hq'), Fin.rev_rev]
  · have hp' := Nat.le_of_not_lt hp
    by_cases hq : (σ p.rev).val < d
    · rw [reflL_of_ge_lt σ hp' hq,
        reflL_of_ge_lt σ ((le_rev_iff _).mpr hq)
          (by rw [Fin.rev_rev, hσ]; exact (rev_lt_iff p).mpr hp'),
        Fin.rev_rev, hσ, Fin.rev_rev]
    · have hq' := Nat.le_of_not_lt hq
      rw [reflL_of_ge_ge σ hp' hq', reflL_of_lt_ge σ ((rev_lt_iff p).mpr hp') hq', Fin.rev_rev]

lemma reflL_ne (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ p ≠ p) (p : Fin (d + d)) :
    reflL σ p ≠ p := by
  by_cases hp : p.val < d
  · by_cases hq : (σ p).val < d
    · rw [reflL_of_lt_lt σ hp hq]; exact hσ p
    · rw [reflL_of_lt_ge σ hp (Nat.le_of_not_lt hq)]; exact rev_ne p
  · have hp' := Nat.le_of_not_lt hp
    by_cases hq : (σ p.rev).val < d
    · rw [reflL_of_ge_lt σ hp' hq]
      intro h
      have h1 := congrArg Fin.rev h
      rw [Fin.rev_rev] at h1
      exact hσ p.rev h1
    · rw [reflL_of_ge_ge σ hp' (Nat.le_of_not_lt hq)]; exact rev_ne p

lemma reflR_invol (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ (σ p) = p) (p : Fin (d + d)) :
    reflR σ (reflR σ p) = p := by
  by_cases hp : d ≤ p.val
  · by_cases hq : d ≤ (σ p).val
    · rw [reflR_of_ge_ge σ hp hq, reflR_of_ge_ge σ hq (by rw [hσ]; exact hp), hσ]
    · have hq' := Nat.lt_of_not_le hq
      rw [reflR_of_ge_lt σ hp hq',
        reflR_of_lt_lt σ ((rev_lt_iff p).mpr hp) (by rw [Fin.rev_rev]; exact hq'), Fin.rev_rev]
  · have hp' := Nat.lt_of_not_le hp
    by_cases hq : d ≤ (σ p.rev).val
    · rw [reflR_of_lt_ge σ hp' hq,
        reflR_of_lt_ge σ ((rev_lt_iff _).mpr hq)
          (by rw [Fin.rev_rev, hσ]; exact (le_rev_iff p).mpr hp'),
        Fin.rev_rev, hσ, Fin.rev_rev]
    · have hq' := Nat.lt_of_not_le hq
      rw [reflR_of_lt_lt σ hp' hq', reflR_of_ge_lt σ ((le_rev_iff p).mpr hp') hq', Fin.rev_rev]

lemma reflR_ne (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ p ≠ p) (p : Fin (d + d)) :
    reflR σ p ≠ p := by
  by_cases hp : d ≤ p.val
  · by_cases hq : d ≤ (σ p).val
    · rw [reflR_of_ge_ge σ hp hq]; exact hσ p
    · rw [reflR_of_ge_lt σ hp (Nat.lt_of_not_le hq)]; exact rev_ne p
  · have hp' := Nat.lt_of_not_le hp
    by_cases hq : d ≤ (σ p.rev).val
    · rw [reflR_of_lt_ge σ hp' hq]
      intro h
      have h1 := congrArg Fin.rev h
      rw [Fin.rev_rev] at h1
      exact hσ p.rev h1
    · rw [reflR_of_lt_lt σ hp' (Nat.lt_of_not_le hq)]; exact rev_ne p

lemma isPairing_reflL {σ : Fin (d + d) → Fin (d + d)} (hσ : IsPairing σ) :
    IsPairing (reflL σ) :=
  ⟨reflL_invol σ hσ.invol, reflL_ne σ hσ.ne⟩

lemma isPairing_reflR {σ : Fin (d + d) → Fin (d + d)} (hσ : IsPairing σ) :
    IsPairing (reflR σ) :=
  ⟨reflR_invol σ hσ.invol, reflR_ne σ hσ.ne⟩

/-- The words compatible with the left reflection. -/
lemma compat_reflL_iff (σ : Fin (d + d) → Fin (d + d)) (u u' : Fin d → ι) :
    Compat (reflL σ) (join u u') ↔ IntL σ u ∧ IntL σ u' ∧ keyL σ u = keyL σ u' := by
  rw [keyL_eq_keyL_iff]
  constructor
  · intro h
    refine ⟨fun p hp hq => ?_, fun p hp hq => ?_, fun p hp hq => ?_⟩
    · have h1 := h p
      rwa [reflL_of_lt_lt σ hp hq, join_of_lt u u' hq, join_of_lt u u' hp] at h1
    · have h1 := h p.rev
      have hp' : d ≤ p.rev.val := (le_rev_iff p).mpr hp
      have hq' : (σ p.rev.rev).val < d := by rw [Fin.rev_rev]; exact hq
      rw [reflL_of_ge_lt σ hp' hq', Fin.rev_rev, join_of_ge u u' ((le_rev_iff _).mpr hq),
        join_of_ge u u' hp', fold_rev, fold_rev] at h1
      exact h1
    · have h1 := h p
      rw [reflL_of_lt_ge σ hp hq, join_of_ge u u' ((le_rev_iff p).mpr hp),
        join_of_lt u u' hp, fold_rev] at h1
      exact h1.symm
  · rintro ⟨h1, h2, h3⟩ p
    by_cases hp : p.val < d
    · by_cases hq : (σ p).val < d
      · rw [reflL_of_lt_lt σ hp hq, join_of_lt u u' hq, join_of_lt u u' hp]
        exact h1 p hp hq
      · have hq' := Nat.le_of_not_lt hq
        rw [reflL_of_lt_ge σ hp hq', join_of_ge u u' ((le_rev_iff p).mpr hp),
          join_of_lt u u' hp, fold_rev]
        exact (h3 p hp hq').symm
    · have hp' := Nat.le_of_not_lt hp
      have hr : p.rev.val < d := (rev_lt_iff p).mpr hp'
      by_cases hq : (σ p.rev).val < d
      · rw [reflL_of_ge_lt σ hp' hq, join_of_ge u u' ((le_rev_iff _).mpr hq),
          join_of_ge u u' hp', fold_rev, ← fold_rev p]
        exact h2 p.rev hr hq
      · have hq' := Nat.le_of_not_lt hq
        rw [reflL_of_ge_ge σ hp' hq', join_of_lt u u' hr, join_of_ge u u' hp', ← fold_rev p]
        exact h3 p.rev hr hq'

/-- The words compatible with the right reflection. -/
lemma compat_reflR_iff (σ : Fin (d + d) → Fin (d + d)) (hσ : ∀ p, σ (σ p) = p)
    (v v' : Fin d → ι) :
    Compat (reflR σ) (join v v') ↔ IntR σ v ∧ IntR σ v' ∧ keyR σ v = keyR σ v' := by
  rw [keyR_eq_keyR_iff σ hσ]
  constructor
  · intro h
    refine ⟨fun p hp hq => ?_, fun p hp hq => ?_, fun p hp hq => ?_⟩
    · have h1 := h p.rev
      have hp' : p.rev.val < d := (rev_lt_iff p).mpr hp
      have hq' : d ≤ (σ p.rev.rev).val := by rw [Fin.rev_rev]; exact hq
      rw [reflR_of_lt_ge σ hp' hq', Fin.rev_rev, join_of_lt v v' ((rev_lt_iff _).mpr hq),
        join_of_lt v v' hp', fold_rev, fold_rev] at h1
      exact h1
    · have h1 := h p
      rwa [reflR_of_ge_ge σ hp hq, join_of_ge v v' hq, join_of_ge v v' hp] at h1
    · have h1 := h p
      rw [reflR_of_ge_lt σ hp hq, join_of_lt v v' ((rev_lt_iff p).mpr hp),
        join_of_ge v v' hp, fold_rev] at h1
      exact h1
  · rintro ⟨h1, h2, h3⟩ p
    by_cases hp : d ≤ p.val
    · by_cases hq : d ≤ (σ p).val
      · rw [reflR_of_ge_ge σ hp hq, join_of_ge v v' hq, join_of_ge v v' hp]
        exact h2 p hp hq
      · have hq' := Nat.lt_of_not_le hq
        rw [reflR_of_ge_lt σ hp hq', join_of_lt v v' ((rev_lt_iff p).mpr hp),
          join_of_ge v v' hp, fold_rev]
        exact h3 p hp hq'
    · have hp' := Nat.lt_of_not_le hp
      have hr : d ≤ p.rev.val := (le_rev_iff p).mpr hp'
      by_cases hq : d ≤ (σ p.rev).val
      · rw [reflR_of_lt_ge σ hp' hq, join_of_lt v v' ((rev_lt_iff _).mpr hq),
          join_of_lt v v' hp', fold_rev, ← fold_rev p]
        exact h1 p.rev hr hq
      · have hq' := Nat.lt_of_not_le hq
        rw [reflR_of_lt_lt σ hp' hq', join_of_ge v v' hr, join_of_lt v v' hp', ← fold_rev p]
        exact (h3 p.rev hr hq').symm

/-! ## Words of length `d + d` as pairs of half-words -/

lemma fold_castAdd (a : Fin d) : fold (Fin.castAdd d a) = a := by
  apply Fin.ext
  rw [fold_val_of_lt (by simp)]
  simp

/-- Words of length `d + d` correspond to pairs of words of length `d`, through `join`. -/
def joinEquiv : (Fin d → ι) × (Fin d → ι) ≃ (Fin (d + d) → ι) where
  toFun uv := join uv.1 uv.2
  invFun w := (fun a => w (Fin.castAdd d a), fun a => w (Fin.castAdd d a).rev)
  left_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · show join u v (Fin.castAdd d a) = u a
      rw [join_of_lt u v (by simp), fold_castAdd]
    · show join u v (Fin.castAdd d a).rev = v a
      rw [join_of_ge u v ((le_rev_iff _).mpr (by simp)), fold_rev, fold_castAdd]
  right_inv := by
    intro w
    funext p
    show join (fun a => w (Fin.castAdd d a)) (fun a => w (Fin.castAdd d a).rev) p = w p
    have := p.isLt
    by_cases hp : p.val < d
    · rw [join_of_lt _ _ hp]
      congr 1
      apply Fin.ext
      simp [fold_val_of_lt hp]
    · have hp' := Nat.le_of_not_lt hp
      rw [join_of_ge _ _ hp']
      congr 1
      apply Fin.ext
      rw [Fin.val_rev, Fin.val_castAdd, fold_val_of_ge hp']
      omega

lemma join_eq_append (u v : Fin d → ι) : join u v = Fin.append u (fun j => v j.rev) := by
  funext p
  refine Fin.addCases (fun a => ?_) (fun a => ?_) p
  · rw [Fin.append_left, join_of_lt u v (by simp), fold_castAdd]
  · rw [Fin.append_right, join_of_ge u v (by simp)]
    congr 1
    apply Fin.ext
    rw [fold_val_of_ge (by simp), Fin.val_rev, Fin.val_natAdd]
    omega

end Split

/-! ## The reflection inequality -/

section Reflect

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma wprod_join (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i) (u v : Fin d → ι) :
    wprod A (join u v) = wprod A u * (wprod A v)ᵀ := by
  rw [join_eq_append, wprod_append, transpose_wprod A hA]

omit [DecidableEq m] in
lemma trace_mul_transpose_eq (M N : Matrix m m ℝ) :
    (M * Nᵀ).trace = ∑ e : m × m, M e.1 e.2 * N e.1 e.2 := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply]

/-- The pairing sum as a sum over pairs of half-words. -/
lemma pairSum_eq_join (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i)
    (τ : Fin (d + d) → Fin (d + d)) :
    pairSum A τ = ∑ u : Fin d → ι, ∑ v : Fin d → ι,
      if Compat τ (join u v) then ∑ e : m × m, wprod A u e.1 e.2 * wprod A v e.1 e.2 else 0 := by
  unfold pairSum
  rw [← Equiv.sum_comp (joinEquiv (ι := ι) (d := d)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  show (if Compat τ (join u v) then (wprod A (join u v)).trace else 0) = _
  rw [wprod_join A hA, trace_mul_transpose_eq]

/-- If compatibility of joined words is a condition on each half together with the equality
of two keys, the pairing sum is a sum over the fibres of the key maps. -/
lemma pairSum_eq_fiber {K : Type*} [DecidableEq K] (A : ι → Matrix m m ℝ)
    (hA : ∀ i, (A i)ᵀ = A i) (τ : Fin (d + d) → Fin (d + d))
    (a b : (Fin d → ι) → Prop) [DecidablePred a] [DecidablePred b] (f g : (Fin d → ι) → K)
    (h : ∀ u v, Compat τ (join u v) ↔ a u ∧ b v ∧ f u = g v) :
    pairSum A τ = ∑ u : Fin d → ι, ∑ v : Fin d → ι,
      if f u = g v then
        ∑ e : m × m, (if a u then wprod A u e.1 e.2 else 0) * (if b v then wprod A v e.1 e.2 else 0)
      else 0 := by
  rw [pairSum_eq_join A hA]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hc : Compat τ (join u v)
  · obtain ⟨ha, hb, hfg⟩ := (h u v).mp hc
    rw [ite_eq_left hc, ite_eq_left hfg]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right hc]
    by_cases hfg : f u = g v
    · rw [ite_eq_left hfg]
      have hab : ¬ (a u ∧ b v) := fun hab => hc ((h u v).mpr ⟨hab.1, hab.2, hfg⟩)
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases ha : a u
      · have hb : ¬ b v := fun hb => hab ⟨ha, hb⟩
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
    · rw [ite_eq_right hfg]

/-- **The reflection inequality.** -/
theorem refl_ineq (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i)
    (σ : Fin (d + d) → Fin (d + d)) (hσ : IsPairing σ) :
    pairSum A σ ^ 2 ≤ pairSum A (reflL σ) * pairSum A (reflR σ)
      ∧ 0 ≤ pairSum A (reflL σ) ∧ 0 ≤ pairSum A (reflR σ) := by
  rw [pairSum_eq_fiber A hA σ (IntL σ) (IntR σ) (keyL σ) (keyR σ) (compat_join_iff σ hσ.invol),
    pairSum_eq_fiber A hA (reflL σ) (IntL σ) (IntL σ) (keyL σ) (keyL σ) (compat_reflL_iff σ),
    pairSum_eq_fiber A hA (reflR σ) (IntR σ) (IntR σ) (keyR σ) (keyR σ)
      (compat_reflR_iff σ hσ.invol)]
  exact ⟨cs_fiber _ _ _ _, fiber_nonneg _ _, fiber_nonneg _ _⟩

end Reflect

end RobustSensitivity
