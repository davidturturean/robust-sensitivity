module

public import Mathlib
public import RobustSensitivity.SensMat
public import RobustSensitivity.EvenWords

@[expose] public section

/-!
# Section 4 of the paper: the number of closed walks in the sensitivity graph

The result of this file is Proposition 4.2: `tr (M ^ (2d)) ≤ (2d-1)‼ * 𝔼 s(x)^d`, stated here
with unnormalized traces (both sides multiplied by `2^n`).

The paper deduces it from the noncommutative Khintchine inequality with the constant of
Buchholz. Here it follows from the bound for the sum over even words (`sum_even_words_le`),
which is the part of that inequality that the argument uses: the matrices `M_i` have nonnegative
entries, a product of them along a word has zero trace unless the word is even, and
`∑ i, M_i ^ 2` is the diagonal matrix of the sensitivities.
-/

open Finset Matrix
open scoped BigOperators Nat

namespace RobustSensitivity

/-- Proposition 4.2 of the paper, with unnormalized traces. -/
theorem trace_pow_le {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (d : ℕ) :
    ((∑ i, sensMat f i) ^ (d + d)).trace
      ≤ ((2 * d - 1)‼ : ℝ) * ∑ x, (sensitivity f x : ℝ) ^ d := by
  have hpos : ∀ w : Fin (d + d) → Fin n, 0 ≤ (wprod (sensMat f) w).trace := by
    intro w
    rw [trace_wprod_sensMat]
    split_ifs
    · positivity
    · exact le_rfl
  have h := sum_even_words_le (sensMat f) (sensMat_transpose f) d hpos
  rw [trace_sum_sensMat_sq_pow] at h
  refine le_trans (le_of_eq ?_) h
  rw [sum_pow_eq_sum_wprod, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : IsEvenWord w
  · rw [if_pos hw]
  · rw [if_neg hw, trace_wprod_sensMat, if_neg hw]

end RobustSensitivity
