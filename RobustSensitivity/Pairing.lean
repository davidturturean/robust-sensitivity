module

public import Mathlib
public import RobustSensitivity.PairingDefs
public import RobustSensitivity.PairingReflect
public import RobustSensitivity.PairingRot
public import RobustSensitivity.PairingReach

@[expose] public section

/-!
# The pairing inequality

For real symmetric matrices `A i` and a pairing `σ` of `2d` positions, the sum over the words
compatible with `σ` of the trace of the product along the word is at most
`trace ((∑ i, A i ^ 2) ^ d)`.
-/

open Finset Matrix
open scoped BigOperators

namespace RobustSensitivity

/-- The pairing inequality. -/
theorem pairSum_le {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i) (d : ℕ)
    (σ : Fin (d + d) → Fin (d + d)) (hσ : IsPairing σ) :
    pairSum A σ ≤ ((∑ i, A i ^ 2) ^ d).trace := by
  classical
  -- a pairing `σm` with the largest sum `μ = pairSum A σm`
  obtain ⟨σm, hσm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun τ : Fin (d + d) → Fin (d + d) => IsPairing τ)) (pairSum A)
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  have hσm' : IsPairing σm := (Finset.mem_filter.mp hσm).2
  have hmax' : ∀ τ : Fin (d + d) → Fin (d + d), IsPairing τ → pairSum A τ ≤ pairSum A σm :=
    fun τ hτ => hmax τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)
  -- the pairings with sum `μ` are closed under rotations and under the left reflection,
  -- hence the adjacent pairing is one of them
  have hM : IsPairing (adjP d) ∧ pairSum A (adjP d) = pairSum A σm := by
    refine reach_adjP (fun τ => IsPairing τ ∧ pairSum A τ = pairSum A σm) (fun τ h => h.1)
      ?_ ?_ σm ⟨hσm', rfl⟩
    · intro τ a b hab h
      exact ⟨isPairing_rot h.1 hab, (pairSum_rot A τ hab).trans h.2⟩
    · intro τ h
      refine ⟨isPairing_reflL h.1, le_antisymm (hmax' _ (isPairing_reflL h.1)) ?_⟩
      obtain ⟨h1, h2, -⟩ := refl_ineq A hA τ h.1
      have h4 := hmax' _ (isPairing_reflR h.1)
      rw [h.2, pow_two] at h1
      by_contra hlt
      have hlt' : pairSum A (reflL τ) < pairSum A σm := lt_of_not_ge hlt
      have hμpos : 0 < pairSum A σm := lt_of_le_of_lt h2 hlt'
      have e1 : pairSum A (reflL τ) * pairSum A (reflR τ)
          ≤ pairSum A (reflL τ) * pairSum A σm := mul_le_mul_of_nonneg_left h4 h2
      have e2 : pairSum A (reflL τ) * pairSum A σm < pairSum A σm * pairSum A σm :=
        mul_lt_mul_of_pos_right hlt' hμpos
      linarith
  calc pairSum A σ ≤ pairSum A σm := hmax' σ hσ
    _ = pairSum A (adjP d) := hM.2.symm
    _ = ((∑ i, A i ^ 2) ^ d).trace := pairSum_adjP A d

end RobustSensitivity
