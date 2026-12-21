module

public import Mathlib

@[expose] public section

/-!
# An exponential bound for robust sensitivity

The Boolean cube `{0,1}^n` is `Fin n → ZMod 2`, with the uniform probability measure. The point
`x ⊕ e_i` (coordinate `i` of `x` flipped) is `x + Pi.single i 1`. Functions on the cube are real
valued, and a Boolean function is one with values in `{1, -1}`.

This is Theorem 1.1 of *An exponential bound for robust sensitivity* (Hexagon 2612.02501v1).
The squared Walsh coefficients sum to one by Parseval. The sum on the left expands the
binomial moment of the size of a random set with these weights. The two inequalities
share the same middle term. The dimension may be zero and the degree may exceed it.
-/

open Finset
open scoped BigOperators

namespace RobustSensitivity

/-- The character `χ_S(x) = (-1)^(∑_{i ∈ S} x_i)` of the cube. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (∑ i ∈ S, (x i).val)

/-- The Fourier coefficient `f̂(S) = 𝔼_x [f(x) χ_S(x)]`, for `x` uniform on the cube. -/
noncomputable def walshCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n)) : ℝ :=
  𝔼 x, f x * walsh S x

/-- The sensitivity `s(x)` of `f` at `x`: the number of coordinates `i` whose flip changes the
value of `f` at `x`. -/
noncomputable def sensitivity {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℕ :=
  #{i : Fin n | f (x + Pi.single i 1) ≠ f x}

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
  sorry

end RobustSensitivity
