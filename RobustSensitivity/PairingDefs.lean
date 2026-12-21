module

public import Mathlib
public import RobustSensitivity.Words

@[expose] public section

/-!
# Pairings of the positions of a word, and the sums attached to them

Definitions shared by the files that prove the inequality of Section 4 of the paper.
-/

open Finset Matrix

namespace RobustSensitivity

variable {ι m : Type*}

/-- A word `w` is compatible with a map `σ` of its positions if it has the same letter at `p`
and at `σ p`, for every position `p`. -/
def Compat {k : ℕ} (σ : Fin k → Fin k) (w : Fin k → ι) : Prop := ∀ p, w (σ p) = w p

instance [DecidableEq ι] {k : ℕ} (σ : Fin k → Fin k) (w : Fin k → ι) : Decidable (Compat σ w) := by
  unfold Compat; infer_instance

/-- A pairing of the positions: an involution without fixed points. -/
structure IsPairing {k : ℕ} (σ : Fin k → Fin k) : Prop where
  invol : ∀ p, σ (σ p) = p
  ne : ∀ p, σ p ≠ p

/-- The sum, over the words compatible with `σ`, of the trace of the product along the word. -/
noncomputable def pairSum [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) {k : ℕ} (σ : Fin k → Fin k) : ℝ :=
  ∑ w : Fin k → ι, if Compat σ w then (wprod A w).trace else 0

end RobustSensitivity
