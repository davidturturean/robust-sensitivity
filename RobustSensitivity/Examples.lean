module

public import Mathlib
public import RobustSensitivity.Cube

@[expose] public section

/-!
# A check of the definitions on the parity functions

These lemmas are not used in the proof of the main theorem. They record that the three
definitions of `Defs.lean` take the expected values on the characters `χ_S`: the Fourier
coefficient of `χ_S` at `S` is `1`, and the sensitivity of the parity function `χ_[n]` is `n` at
every point. For `f = χ_[n]` the random set of the main theorem is therefore `[n]` with
probability one, and the main theorem reads `binom(n, d) ≤ 2^(-d) binom(2d, d) n^d`.
-/

open Finset
open scoped BigOperators

namespace RobustSensitivity

variable {n : ℕ}

private lemma walsh_mul_self_aux (S : Finset (Fin n)) (x : Fin n → ZMod 2) : walsh S x * walsh S x = 1 := by
  rw [walsh_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sg_mul_self (x i)

/-- The Fourier coefficient of the character `χ_S` at `S` is `1`. -/
lemma walshCoeff_walsh_self (S : Finset (Fin n)) : walshCoeff (walsh S) S = 1 := by
  unfold walshCoeff
  simp only [walsh_mul_self_aux]
  exact Fintype.expect_const 1

/-- Flipping one coordinate changes the sign of the parity function. -/
lemma walsh_univ_add_single (x : Fin n → ZMod 2) (i : Fin n) :
    walsh univ (x + Pi.single i 1) = -walsh univ x := by
  rw [walsh_eq_prod, walsh_eq_prod]
  simp only [Pi.add_apply, sg_add, Finset.prod_mul_distrib]
  have h : ∏ j : Fin n, sg ((Pi.single i 1 : Fin n → ZMod 2) j) = -1 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h, mul_neg_one]

/-- The sensitivity of the parity function is `n` at every point. -/
lemma sensitivity_walsh_univ (x : Fin n → ZMod 2) :
    sensitivity (walsh (univ : Finset (Fin n))) x = n := by
  unfold sensitivity
  have h : ∀ i : Fin n, walsh univ (x + Pi.single i 1) ≠ walsh univ x := by
    intro i hi
    rw [walsh_univ_add_single] at hi
    have h1 := walsh_mul_self_aux univ x
    have h2 : walsh univ x = 0 := by linarith
    rw [h2] at h1
    norm_num at h1
  rw [Finset.filter_true_of_mem fun i _ => h i]
  simp

end RobustSensitivity
