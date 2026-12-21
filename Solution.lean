module

public import Mathlib
public import RobustSensitivity.Defs
public import RobustSensitivity.Walks
public import RobustSensitivity.Average

@[expose] public section

/-!
# The main theorem

Theorem 1.1 of *An exponential bound for robust sensitivity* (Hexagon 2612.02501v1).
-/

open Finset Matrix
open scoped BigOperators Nat

namespace RobustSensitivity

/-- `(2d-1)‼ * 2^d = binom(2d, d) * d!`. -/
lemma doubleFactorial_mul_two_pow (d : ℕ) :
    (2 * d - 1)‼ * 2 ^ d = (2 * d).choose d * d ! := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h1 : (2 * d)! = (2 * d)‼ * (2 * d - 1)‼ := by
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * d - 1)
    rwa [show 2 * d - 1 + 1 = 2 * d by omega] at h
  have h2 : (2 * d).choose d * d ! * d ! = (2 * d)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rwa [show 2 * d - d = d by omega] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos d)
  rw [h2, h1, Nat.doubleFactorial_two_mul]
  ring

/-- **Theorem 1.1.** For every Boolean function `f : {0,1}^n → {1,-1}` and every integer
`d ≥ 1`,
`𝔼 binom(Z, d) ≤ 2^(-d) * binom(2d, d) * 𝔼_x s(x)^d ≤ 2^d * 𝔼_x s(x)^d`,
where `Z = |S|` for a random set `S` drawn with probability `f̂(S)^2`, so that
`𝔼 binom(Z, d) = ∑ S, f̂(S)^2 * binom(|S|, d)`, and `x` is uniform on the cube. -/
theorem robust_sensitivity {n d : ℕ} (hd : 1 ≤ d) (f : (Fin n → ZMod 2) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
        ≤ ((2 * d).choose d : ℝ) / 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d ∧
      ((2 * d).choose d : ℝ) / 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d
        ≤ 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d := by
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    simp [ZMod.card]
  have hE : 𝔼 x, (sensitivity f x : ℝ) ^ d = (∑ x, (sensitivity f x : ℝ) ^ d) / 2 ^ n := by
    rw [Fintype.expect_eq_sum_div_card, hcard]
    push_cast
    rfl
  have hE0 : 0 ≤ 𝔼 x, (sensitivity f x : ℝ) ^ d := by
    rw [hE]
    positivity
  have hfac : (0 : ℝ) < (d ! : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have key : ((2 * d - 1)‼ : ℝ) * 2 ^ d = ((2 * d).choose d : ℝ) * (d ! : ℝ) := by
    exact_mod_cast doubleFactorial_mul_two_pow d
  constructor
  · have h1 := factorial_mul_binomMoment_le f hf hd
    have h2 := trace_pow_le f d
    have h3 : (d ! : ℝ) * ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
        ≤ ((2 * d - 1)‼ : ℝ) * 𝔼 x, (sensitivity f x : ℝ) ^ d := by
      rw [hE]
      calc (d ! : ℝ) * ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
          ≤ ((∑ i, sensMat f i) ^ (d + d)).trace / 2 ^ n := h1
        _ ≤ (((2 * d - 1)‼ : ℝ) * ∑ x, (sensitivity f x : ℝ) ^ d) / 2 ^ n := by gcongr
        _ = ((2 * d - 1)‼ : ℝ) * ((∑ x, (sensitivity f x : ℝ) ^ d) / 2 ^ n) := by ring
    have h4 : ((2 * d).choose d : ℝ) / 2 ^ d = ((2 * d - 1)‼ : ℝ) / (d ! : ℝ) := by
      rw [div_eq_div_iff (by positivity) hfac.ne']
      linarith [key]
    rw [h4, div_mul_eq_mul_div, le_div_iff₀ hfac]
    linarith [h3]
  · have hc : ((2 * d).choose d : ℝ) ≤ 2 ^ d * 2 ^ d := by
      have h := Nat.choose_le_two_pow (2 * d) d
      have h' : ((2 * d).choose d : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by exact_mod_cast h
      have h'' : (2 : ℝ) ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
      exact h'.trans_eq h''
    have h5 : ((2 * d).choose d : ℝ) / 2 ^ d ≤ 2 ^ d := by
      rw [div_le_iff₀ (by positivity)]
      exact hc
    exact mul_le_mul_of_nonneg_right h5 hE0

end RobustSensitivity
