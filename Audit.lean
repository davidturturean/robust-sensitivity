module

public import RobustSensitivity

/-!
# Audit

Prints the statement of every exported theorem and the axioms it depends on, and fails if any of
them depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Run with `lake env lean Audit.lean` after `lake build RobustSensitivity`.
-/

open Lean Elab Command in
/-- `#assert_standard_axioms c₁ c₂ …` fails unless each constant depends only on the three
standard axioms. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← collectAxioms n
    let bad := axs.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if bad.isEmpty then
      logInfo m!"OK {n}: {axs.toList}"
    else
      throwError "{n} depends on non-standard axioms: {bad.toList}"

/-! ## The three definitions used by the statement of the main theorem -/

#print RobustSensitivity.walsh
#print RobustSensitivity.walshCoeff
#print RobustSensitivity.sensitivity

/-! ## Theorem 1.1 -/

#check @RobustSensitivity.robust_sensitivity
#print axioms RobustSensitivity.robust_sensitivity

/-! ## The other statements of the paper, and the inequality used in place of Theorem 4.1 -/

-- The numbers `f̂(S)^2` are the probabilities of a random set (Section 1), and Parseval's identity.
#check @RobustSensitivity.sum_sq_walshCoeff_eq_one
#print axioms RobustSensitivity.sum_sq_walshCoeff_eq_one
#check @RobustSensitivity.sum_sq_walshCoeff
#print axioms RobustSensitivity.sum_sq_walshCoeff
-- Lemma 2.1.
#check @RobustSensitivity.gam_mul_self
#print axioms RobustSensitivity.gam_mul_self
#check @RobustSensitivity.gam_anticomm
#print axioms RobustSensitivity.gam_anticomm
#check @RobustSensitivity.Amat_mul_self
#print axioms RobustSensitivity.Amat_mul_self
-- Lemma 2.2.
#check @RobustSensitivity.trace_Gam_mul_B_pow
#print axioms RobustSensitivity.trace_Gam_mul_B_pow
-- Proposition 2.4.
#check @RobustSensitivity.face_bound
#print axioms RobustSensitivity.face_bound
-- Lemma 3.1.
#check @RobustSensitivity.expect_subAvg_sq
#print axioms RobustSensitivity.expect_subAvg_sq
-- Proposition 3.2.
#check @RobustSensitivity.factorial_mul_binomMoment_le
#print axioms RobustSensitivity.factorial_mul_binomMoment_le
-- The pairing inequality and the bound for the sum over even words (used in place of Theorem 4.1).
#check @RobustSensitivity.pairSum_le
#print axioms RobustSensitivity.pairSum_le
#check @RobustSensitivity.sum_even_words_le
#print axioms RobustSensitivity.sum_even_words_le
-- Proposition 4.2.
#check @RobustSensitivity.trace_pow_le
#print axioms RobustSensitivity.trace_pow_le
-- The check of the definitions on the parity functions.
#check @RobustSensitivity.walshCoeff_walsh_self
#print axioms RobustSensitivity.walshCoeff_walsh_self
#check @RobustSensitivity.sensitivity_walsh_univ
#print axioms RobustSensitivity.sensitivity_walsh_univ

/-! ## Machine check of the axiom lists -/

#assert_standard_axioms RobustSensitivity.robust_sensitivity
  RobustSensitivity.sum_sq_walshCoeff_eq_one RobustSensitivity.sum_sq_walshCoeff
  RobustSensitivity.gam_mul_self RobustSensitivity.gam_anticomm RobustSensitivity.Amat_mul_self
  RobustSensitivity.trace_Gam_mul_B_pow RobustSensitivity.face_bound
  RobustSensitivity.expect_subAvg_sq RobustSensitivity.factorial_mul_binomMoment_le
  RobustSensitivity.pairSum_le RobustSensitivity.sum_even_words_le RobustSensitivity.trace_pow_le
  RobustSensitivity.walshCoeff_walsh_self RobustSensitivity.sensitivity_walsh_univ
