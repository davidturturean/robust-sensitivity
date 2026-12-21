module

public import Mathlib
public import RobustSensitivity.PairingReflect
public import RobustSensitivity.PairingRot

@[expose] public section

/-!
# Reaching the adjacent pairing

A set of pairings of `Fin (d + d)` that is closed under conjugation by rotations and under the
left reflection, and is not empty, contains the adjacent pairing `adjP d`
(`reach_adjP`). This is pure combinatorics of the positions.
-/

namespace RobustSensitivity

variable {d : ℕ}

/-- `Adj σ s k`: the map `σ` pairs `s + 2j ↔ s + 2j + 1` for all `j < k`. -/
def Adj (σ : Fin (d + d) → Fin (d + d)) (s k : ℕ) : Prop :=
  ∀ p : Fin (d + d), s ≤ p.val → p.val < s + 2 * k →
    ((p.val - s) % 2 = 0 → (σ p).val = p.val + 1) ∧
    ((p.val - s) % 2 = 1 → (σ p).val = p.val - 1)

/-- Conjugating by the rotation by `a` moves a window of adjacent pairs up by `a`. -/
lemma adj_shift_up (σ : Fin (d + d) → Fin (d + d)) {s k a b : ℕ} (hab : a + b = d + d)
    (h : Adj σ s k) (hs : s + 2 * k + a ≤ d + d) :
    Adj (fun p => rot a (σ (rot b p))) (s + a) k := by
  intro p hp1 hp2
  have hp := p.isLt
  have hq : (rot b p).val = p.val + b - (d + d) := rot_val_of_ge (by omega) (by omega)
  have h1 := h (rot b p) (by omega) (by omega)
  have h3 : (rot a (σ (rot b p))).val = (σ (rot b p)).val + a := rot_val_of_lt (by omega)
  show ((p.val - (s + a)) % 2 = 0 → (rot a (σ (rot b p))).val = p.val + 1) ∧
    ((p.val - (s + a)) % 2 = 1 → (rot a (σ (rot b p))).val = p.val - 1)
  rw [h3]
  omega

/-- Conjugating by the rotation by `-b` moves a window of adjacent pairs down by `b`. -/
lemma adj_shift_down (σ : Fin (d + d) → Fin (d + d)) {s k a b : ℕ} (hab : a + b = d + d)
    (h : Adj σ s k) (hs : s + 2 * k ≤ d + d) (hbs : b ≤ s) :
    Adj (fun p => rot a (σ (rot b p))) (s - b) k := by
  intro p hp1 hp2
  have hp := p.isLt
  have hq : (rot b p).val = p.val + b := rot_val_of_lt (by omega)
  have h1 := h (rot b p) (by omega) (by omega)
  have h3 : (rot a (σ (rot b p))).val = (σ (rot b p)).val + a - (d + d) :=
    rot_val_of_ge (by omega) (by omega)
  show ((p.val - (s - b)) % 2 = 0 → (rot a (σ (rot b p))).val = p.val + 1) ∧
    ((p.val - (s - b)) % 2 = 1 → (rot a (σ (rot b p))).val = p.val - 1)
  rw [h3]
  omega

/-- The left reflection doubles a window of adjacent pairs that ends at the middle. -/
lemma adj_reflL_double (σ : Fin (d + d) → Fin (d + d)) {k : ℕ} (hk : 2 * k ≤ d)
    (h : Adj σ (d - 2 * k) k) : Adj (reflL σ) (d - 2 * k) (2 * k) := by
  intro p hp1 hp2
  by_cases hp : p.val < d
  · have h1 := h p hp1 (by omega)
    have hq : (σ p).val < d := by omega
    rw [reflL_of_lt_lt σ hp hq]
    exact h1
  · have hp' : d ≤ p.val := by omega
    have hr : p.rev.val = d + d - (p.val + 1) := Fin.val_rev p
    have h1 := h p.rev (by omega) (by omega)
    have hq : (σ p.rev).val < d := by omega
    rw [reflL_of_ge_lt σ hp' hq, Fin.val_rev]
    omega

/-- If the partner of the position `d - 1` is in the right half, the left reflection pairs
`d - 1` with `d`. -/
lemma adj_reflL_mid (σ : Fin (d + d) → Fin (d + d)) (hd : 1 ≤ d)
    (h : ∀ p : Fin (d + d), p.val = d - 1 → d ≤ (σ p).val) : Adj (reflL σ) (d - 1) 1 := by
  intro p hp1 hp2
  by_cases hp : p.val < d
  · have hq := h p (by omega)
    rw [reflL_of_lt_ge σ hp hq, Fin.val_rev]
    omega
  · have hp' : d ≤ p.val := by omega
    have hr : p.rev.val = d + d - (p.val + 1) := Fin.val_rev p
    have hq := h p.rev (by omega)
    rw [reflL_of_ge_ge σ hp' hq, Fin.val_rev]
    omega

/-- If the adjacent pairs cover the left half, the left reflection is the adjacent pairing. -/
lemma reflL_eq_adjP (σ : Fin (d + d) → Fin (d + d)) {k : ℕ} (hk : d ≤ 2 * k)
    (h : Adj σ 0 k) : reflL σ = adjP d := by
  funext p
  apply Fin.ext
  have hlt := p.isLt
  by_cases hp : p.val < d
  · have h1 := h p (by omega) (by omega)
    by_cases he : p.val % 2 = 0
    · rw [adjP_val_even he]
      by_cases hq : (σ p).val < d
      · rw [reflL_of_lt_lt σ hp hq]; omega
      · rw [reflL_of_lt_ge σ hp (by omega), Fin.val_rev]; omega
    · rw [adjP_val_odd (by omega)]
      have hq : (σ p).val < d := by omega
      rw [reflL_of_lt_lt σ hp hq]; omega
  · have hp' : d ≤ p.val := by omega
    have hr : p.rev.val = d + d - (p.val + 1) := Fin.val_rev p
    have h1 := h p.rev (by omega) (by omega)
    by_cases he : p.val % 2 = 0
    · rw [adjP_val_even he]
      have hq : (σ p.rev).val < d := by omega
      rw [reflL_of_ge_lt σ hp' hq, Fin.val_rev]; omega
    · rw [adjP_val_odd (by omega)]
      by_cases hq : (σ p.rev).val < d
      · rw [reflL_of_ge_lt σ hp' hq, Fin.val_rev]; omega
      · rw [reflL_of_ge_ge σ hp' (by omega), Fin.val_rev]; omega

section Reach

variable (M : (Fin (d + d) → Fin (d + d)) → Prop)

/-- Doubling the run of adjacent pairs until it covers the left half. -/
lemma reach_of_adj
    (hrot : ∀ σ (a b : ℕ), a + b = d + d → M σ → M (fun p => rot a (σ (rot b p))))
    (hrefl : ∀ σ, M σ → M (reflL σ)) :
    ∀ (t k : ℕ), d - k ≤ t → 1 ≤ k → ∀ σ, M σ → Adj σ 0 k → M (adjP d) := by
  intro t
  induction t with
  | zero =>
    intro k hk hk1 σ hσ h
    rw [← reflL_eq_adjP σ (by omega) h]
    exact hrefl σ hσ
  | succ t ih =>
    intro k hk hk1 σ hσ h
    by_cases hdk : d ≤ 2 * k
    · rw [← reflL_eq_adjP σ hdk h]
      exact hrefl σ hσ
    · have h1 := adj_shift_up σ (a := d - 2 * k) (b := d + d - (d - 2 * k)) (by omega) h
        (by omega)
      rw [Nat.zero_add] at h1
      have hM1 := hrot σ (d - 2 * k) (d + d - (d - 2 * k)) (by omega) hσ
      have h2 := adj_reflL_double _ (by omega) h1
      have hM2 := hrefl _ hM1
      have h3 := adj_shift_down _ (a := d + d - (d - 2 * k)) (b := d - 2 * k) (by omega) h2
        (by omega) le_rfl
      rw [Nat.sub_self] at h3
      have hM3 := hrot _ (d + d - (d - 2 * k)) (d - 2 * k) (by omega) hM2
      exact ih (2 * k) (by omega) (by omega) _ hM3 h3

/-- A first adjacent pair. -/
lemma exists_adj_one (hpair : ∀ σ, M σ → IsPairing σ)
    (hrot : ∀ σ (a b : ℕ), a + b = d + d → M σ → M (fun p => rot a (σ (rot b p))))
    (hrefl : ∀ σ, M σ → M (reflL σ)) (hd : 1 ≤ d)
    (σ : Fin (d + d) → Fin (d + d)) (hσ : M σ) : ∃ σ', M σ' ∧ Adj σ' 0 1 := by
  obtain ⟨σ₁, hM1, h1⟩ :
      ∃ σ₁, M σ₁ ∧ ∀ p : Fin (d + d), p.val = d - 1 → d ≤ (σ₁ p).val := by
    obtain ⟨p0, hp0⟩ : ∃ p0 : Fin (d + d), p0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have hq0 : (σ p0).val ≠ 0 := fun h => (hpair σ hσ).ne p0 (Fin.ext (by rw [h, hp0]))
    have hqlt := (σ p0).isLt
    by_cases hq : (σ p0).val ≤ d
    · refine ⟨fun p => rot (d - 1) (σ (rot (d + 1) p)), hrot σ _ _ (by omega) hσ,
        fun p hp => ?_⟩
      have e1 : rot (d + 1) p = p0 := by
        apply Fin.ext
        rw [rot_val_of_ge (by omega) (by omega)]
        omega
      show d ≤ (rot (d - 1) (σ (rot (d + 1) p))).val
      rw [e1, rot_val_of_lt (by omega)]
      omega
    · refine ⟨fun p => rot (3 * d - 1 - (σ p0).val) (σ (rot ((σ p0).val + 1 - d) p)),
        hrot σ _ _ (by omega) hσ, fun p hp => ?_⟩
      have e1 : rot ((σ p0).val + 1 - d) p = σ p0 := by
        apply Fin.ext
        rw [rot_val_of_lt (by omega)]
        omega
      show d ≤ (rot (3 * d - 1 - (σ p0).val) (σ (rot ((σ p0).val + 1 - d) p))).val
      rw [e1, (hpair σ hσ).invol, rot_val_of_lt (by omega)]
      omega
  have h2 := adj_reflL_mid σ₁ hd h1
  have h3 := adj_shift_down (reflL σ₁) (a := d + 1) (b := d - 1) (by omega) h2 (by omega) le_rfl
  rw [Nat.sub_self] at h3
  exact ⟨_, hrot _ _ _ (by omega) (hrefl σ₁ hM1), h3⟩

/-- **Reaching the adjacent pairing.** A nonempty set of pairings closed under conjugation by
rotations and under the left reflection contains the adjacent pairing. -/
theorem reach_adjP (hpair : ∀ σ, M σ → IsPairing σ)
    (hrot : ∀ σ (a b : ℕ), a + b = d + d → M σ → M (fun p => rot a (σ (rot b p))))
    (hrefl : ∀ σ, M σ → M (reflL σ))
    (σ : Fin (d + d) → Fin (d + d)) (hσ : M σ) : M (adjP d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h : σ = adjP 0 := funext fun p => absurd p.isLt (by omega)
    rw [← h]
    exact hσ
  · obtain ⟨σ', hM', h'⟩ := exists_adj_one M hpair hrot hrefl hd σ hσ
    exact reach_of_adj M hrot hrefl d 1 (by omega) le_rfl σ' hM' h'

end Reach

end RobustSensitivity
