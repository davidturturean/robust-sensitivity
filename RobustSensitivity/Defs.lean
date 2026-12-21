module

public import Mathlib

@[expose] public section

/-!
# Definitions for the statement of the main theorem

The Boolean cube `{0,1}^n` is `Fin n → ZMod 2`, with the uniform probability measure; the point
`x ⊕ e_i` (coordinate `i` of `x` flipped) is `x + Pi.single i 1`. Functions on the cube are real
valued, and a Boolean function is one with values in `{1, -1}`.

This file contains only the three definitions that the statement of the main theorem needs.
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

end RobustSensitivity
