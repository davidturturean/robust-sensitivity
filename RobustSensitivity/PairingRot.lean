module

public import Mathlib
public import RobustSensitivity.PairingDefs

@[expose] public section

/-!
# Rotations of pairings, and the adjacent pairing

* `pairSum_rot`: the pairing sum does not change when the pairing is conjugated by a cyclic
  rotation of the positions.
* `pairSum_adjP`: the pairing sum of the adjacent pairing `2j ↔ 2j+1` is
  `trace ((∑ i, A i ^ 2) ^ d)`.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

/-! ## Rotations -/

section Rot

variable {n : ℕ}

/-- The cyclic rotation of the positions by `r` steps (used for `r ≤ n` only). -/
def rot (r : ℕ) (p : Fin n) : Fin n :=
  if h : p.val + r < n then ⟨p.val + r, h⟩
  else if h' : p.val + r - n < n then ⟨p.val + r - n, h'⟩ else p

lemma rot_val_of_lt {r : ℕ} {p : Fin n} (h : p.val + r < n) : (rot r p).val = p.val + r := by
  simp [rot, h]

lemma rot_val_of_ge {r : ℕ} {p : Fin n} (hr : r ≤ n) (h : n ≤ p.val + r) :
    (rot r p).val = p.val + r - n := by
  have h1 : ¬ p.val + r < n := Nat.not_lt.mpr h
  have h2 : p.val + r - n < n := by have := p.isLt; omega
  simp [rot, h1, h2]

lemma rot_rot {a b : ℕ} (hab : a + b = n) (p : Fin n) : rot a (rot b p) = p := by
  have := p.isLt
  apply Fin.ext
  by_cases h : p.val + b < n
  · have h1 := rot_val_of_lt h
    rw [rot_val_of_ge (by omega) (by omega)]; omega
  · have h1 := rot_val_of_ge (r := b) (p := p) (by omega) (by omega)
    rw [rot_val_of_lt (by omega)]; omega

lemma isPairing_rot {σ : Fin n → Fin n} (hσ : IsPairing σ) {a b : ℕ} (hab : a + b = n) :
    IsPairing (fun p => rot a (σ (rot b p))) := by
  have hba : b + a = n := by omega
  constructor
  · intro p
    show rot a (σ (rot b (rot a (σ (rot b p))))) = p
    rw [rot_rot hba, hσ.invol, rot_rot hab]
  · intro p h
    have h1 : rot b (rot a (σ (rot b p))) = rot b p := congrArg (rot b) h
    rw [rot_rot hba] at h1
    exact hσ.ne _ h1

/-- Rotation of words, as an equivalence. -/
def rotEquiv (ι : Type*) {a b : ℕ} (hab : a + b = n) : (Fin n → ι) ≃ (Fin n → ι) where
  toFun w p := w (rot b p)
  invFun w p := w (rot a p)
  left_inv w := by
    funext p
    show w (rot b (rot a p)) = w p
    rw [rot_rot (by omega)]
  right_inv w := by
    funext p
    show w (rot a (rot b p)) = w p
    rw [rot_rot hab]

end Rot

section RotSum

variable {ι m : Type*} [Fintype m] [DecidableEq m]

/-- The trace of the product along a word is invariant under cyclic rotations of the word. -/
lemma trace_wprod_rot (A : ι → Matrix m m ℝ) {n : ℕ} (w : Fin n → ι) (r : ℕ) (hr : r ≤ n) :
    (wprod A (fun p => w (rot r p))).trace = (wprod A w).trace := by
  cases n with
  | zero =>
    have h : (fun p => w (rot r p)) = w := funext fun p => p.elim0
    rw [h]
  | succ k =>
    induction r with
    | zero =>
      have h : (fun p => w (rot 0 p)) = w := by
        funext p
        congr 1
        apply Fin.ext
        rw [rot_val_of_lt (by have := p.isLt; omega)]
        omega
      rw [h]
    | succ r ih =>
      have key : (fun p => w (rot (r + 1) p))
          = (Fin.snoc (fun j : Fin k => w (rot r j.succ)) (w (rot r 0)) : Fin (k + 1) → ι) := by
        funext p
        refine Fin.lastCases ?_ (fun j => ?_) p
        · rw [Fin.snoc_last]
          congr 1
          apply Fin.ext
          rw [rot_val_of_ge hr (by simp), rot_val_of_lt (by simp; omega)]
          simp only [Fin.val_last, Fin.val_zero]
          omega
        · rw [Fin.snoc_castSucc]
          congr 1
          apply Fin.ext
          have := j.isLt
          by_cases h : j.val + (r + 1) < k + 1
          · rw [rot_val_of_lt (by simpa using h), rot_val_of_lt (by simp; omega)]
            simp; omega
          · rw [rot_val_of_ge hr (by simp; omega), rot_val_of_ge (by omega) (by simp; omega)]
            simp; omega
      rw [key]
      exact (trace_wprod_rotate A (fun p => w (rot r p))).trans (ih (by omega))

variable [Fintype ι] [DecidableEq ι]

/-- **Rotation invariance.** Conjugating the pairing by a rotation does not change the sum. -/
theorem pairSum_rot (A : ι → Matrix m m ℝ) {n : ℕ} (σ : Fin n → Fin n) {a b : ℕ}
    (hab : a + b = n) :
    pairSum A (fun p => rot a (σ (rot b p))) = pairSum A σ := by
  have hba : b + a = n := by omega
  unfold pairSum
  rw [← Equiv.sum_comp (rotEquiv ι hab)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : Compat (fun p => rot a (σ (rot b p))) (rotEquiv ι hab w) ↔ Compat σ w := by
    constructor
    · intro h q
      have h1 : w (rot b (rot a (σ (rot b (rot a q))))) = w (rot b (rot a q)) := h (rot a q)
      rwa [rot_rot hba, rot_rot hba] at h1
    · intro h p
      show w (rot b (rot a (σ (rot b p)))) = w (rot b p)
      rw [rot_rot hba]
      exact h _
  have ht : (wprod A (rotEquiv ι hab w)).trace = (wprod A w).trace :=
    trace_wprod_rot A w b (by omega)
  by_cases h : Compat σ w
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h), ht]
  · rw [ite_eq_right h, ite_eq_right (mt hc.mp h)]

end RotSum

/-! ## The adjacent pairing -/

section Adjacent

variable {ι : Type*} {d : ℕ}

/-- The adjacent pairing `2j ↔ 2j+1`. -/
def adjP (d : ℕ) (p : Fin (d + d)) : Fin (d + d) :=
  if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.isLt; omega⟩
  else ⟨p.val - 1, by have := p.isLt; omega⟩

lemma adjP_val_even {p : Fin (d + d)} (h : p.val % 2 = 0) : (adjP d p).val = p.val + 1 := by
  simp [adjP, h]

lemma adjP_val_odd {p : Fin (d + d)} (h : p.val % 2 = 1) : (adjP d p).val = p.val - 1 := by
  have h' : ¬ p.val % 2 = 0 := by omega
  simp [adjP, h']

lemma isPairing_adjP (d : ℕ) : IsPairing (adjP d) := by
  constructor
  · intro p
    apply Fin.ext
    by_cases h : p.val % 2 = 0
    · have h1 := adjP_val_even h
      rw [adjP_val_odd (by omega)]; omega
    · have h1 := adjP_val_odd (p := p) (by omega)
      rw [adjP_val_even (by omega)]; omega
  · intro p hp
    have h0 := congrArg Fin.val hp
    by_cases h : p.val % 2 = 0
    · rw [adjP_val_even h] at h0; omega
    · rw [adjP_val_odd (by omega)] at h0; omega

/-- The word `(v 0, v 0, v 1, v 1, …)`. -/
def dbl (v : Fin d → ι) (p : Fin (d + d)) : ι :=
  v ⟨p.val / 2, by have := p.isLt; omega⟩

lemma compat_adjP_dbl (v : Fin d → ι) : Compat (adjP d) (dbl v) := by
  intro p
  show v ⟨(adjP d p).val / 2, _⟩ = v ⟨p.val / 2, _⟩
  congr 1
  apply Fin.ext
  show (adjP d p).val / 2 = p.val / 2
  by_cases h : p.val % 2 = 0
  · rw [adjP_val_even h]; omega
  · rw [adjP_val_odd (by omega)]; omega

lemma dbl_half_of_compat {w : Fin (d + d) → ι} (hw : Compat (adjP d) w) :
    dbl (fun j : Fin d => w ⟨2 * j.val, by omega⟩) = w := by
  funext p
  have hp := p.isLt
  show w ⟨2 * (p.val / 2), _⟩ = w p
  by_cases h : p.val % 2 = 0
  · congr 1
    apply Fin.ext
    show 2 * (p.val / 2) = p.val
    omega
  · have h1 := hw ⟨p.val - 1, by omega⟩
    have h2 : adjP d ⟨p.val - 1, by omega⟩ = p := by
      apply Fin.ext
      rw [adjP_val_even (by show (p.val - 1) % 2 = 0; omega)]
      show p.val - 1 + 1 = p.val
      omega
    rw [h2] at h1
    rw [h1]
    congr 1
    apply Fin.ext
    show 2 * (p.val / 2) = p.val - 1
    omega

end Adjacent

section AdjacentSum

variable {ι m : Type*} [Fintype m] [DecidableEq m]

lemma wprod_dbl_aux (A : ι → Matrix m m ℝ) :
    ∀ (d n : ℕ) (_ : n = d + d) (w : Fin n → ι) (v : Fin d → ι),
      (∀ (p : Fin n) (h : p.val / 2 < d), w p = v ⟨p.val / 2, h⟩) →
      wprod A w = wprod (fun i => A i ^ 2) v := by
  intro d
  induction d with
  | zero =>
    intro n hn w v _
    obtain rfl : n = 0 := by omega
    rw [wprod_zero, wprod_zero]
  | succ d ih =>
    intro n hn w v hwv
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨d + d, by omega⟩
    have h0 : w 0 = v 0 := by
      rw [hwv 0 (by simp)]
      exact congrArg v (Fin.ext (by simp))
    have h1 : w (Fin.succ 0) = v 0 := by
      rw [hwv (Fin.succ 0) (by simp)]
      exact congrArg v (Fin.ext (by simp))
    have h2 : wprod A (fun j : Fin n' => w j.succ.succ)
        = wprod (fun i => A i ^ 2) (fun j : Fin d => v j.succ) := by
      refine ih n' (by omega) _ _ (fun p h => ?_)
      have hp := p.isLt
      rw [hwv p.succ.succ (by simp; omega)]
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [wprod_succ A w, wprod_succ A (fun j : Fin (n' + 1) => w j.succ),
      wprod_succ (fun i => A i ^ 2) v, h2, h0, h1, pow_two, mul_assoc]

lemma wprod_dbl (A : ι → Matrix m m ℝ) {d : ℕ} (v : Fin d → ι) :
    wprod A (dbl v) = wprod (fun i => A i ^ 2) v :=
  wprod_dbl_aux A d (d + d) rfl (dbl v) v (fun _ _ => rfl)

variable [Fintype ι] [DecidableEq ι]

/-- **The adjacent pairing.** Its sum is `trace ((∑ i, A i ^ 2) ^ d)`. -/
theorem pairSum_adjP (A : ι → Matrix m m ℝ) (d : ℕ) :
    pairSum A (adjP d) = ((∑ i, A i ^ 2) ^ d).trace := by
  rw [sum_pow_eq_sum_wprod, Matrix.trace_sum]
  unfold pairSum
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => fun j : Fin d => w ⟨2 * j.val, by omega⟩) dbl ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_univ _
  · intro v _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, compat_adjP_dbl v⟩
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact dbl_half_of_compat hw.2
  · intro v _
    funext j
    show v ⟨2 * j.val / 2, _⟩ = v j
    congr 1
    apply Fin.ext
    show 2 * j.val / 2 = j.val
    omega
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [← wprod_dbl, dbl_half_of_compat hw.2]

end AdjacentSum

end RobustSensitivity
