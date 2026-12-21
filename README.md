# An exponential bound for robust sensitivity

This Lean 4 project proves Theorem 1.1 of [An exponential bound for robust sensitivity](https://hexagonmath.org/abs/2612.02501) for every dimension and every integer $d \geq 1$. It bounds the $d$th binomial moment of the Fourier level of a Boolean function by $2^{-d}\binom{2d}{d}$ times the $d$th moment of its sensitivity.

The proof is in [Main.lean](RobustSensitivity/Main.lean). The definitions of the Walsh characters, Fourier coefficients and sensitivity are in [Defs.lean](RobustSensitivity/Defs.lean). The theorem is identical in the first two manuscript versions.

## Check the proof

With [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root. The toolchain and manifest pin Lean 4.35.0 and Mathlib v4.35.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions and statements and rejects any of the 15 checked results that use axioms outside `propext`, `Classical.choice` and `Quot.sound`. See the [audit output](AUDIT_OUTPUT.txt) and [source checksums](SOURCES.sha256) for the module build.

## Comparator

[Challenge.lean](Challenge.lean) defines the three quantities and states Theorem 1.1.
Its one deliberate placeholder is the question for Comparator. [Solution.lean](Solution.lean)
proves the theorem without placeholders. The definitions and the proof are also
part of the build in [RobustSensitivity](RobustSensitivity). The formalization uses
the standard three Lean axioms. The Comparator configuration is [comparator.json](comparator.json).

## Theorem 1.1

```lean
theorem robust_sensitivity {n d : ℕ} (hd : 1 ≤ d) (f : (Fin n → ZMod 2) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), walshCoeff f S ^ 2 * (S.card.choose d : ℝ)
        ≤ ((2 * d).choose d : ℝ) / 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d ∧
      ((2 * d).choose d : ℝ) / 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d
        ≤ 2 ^ d * 𝔼 x, (sensitivity f x : ℝ) ^ d
```

Here $S$ ranges over subsets of the coordinates. The weight of $S$ is the square of its Fourier coefficient, so the sum on the left is the expectation in the paper.

## Correspondence with the paper

| Paper | Lean name | File |
|---|---|---|
| Lemma 2.1 | `gam_mul_self`, `gam_anticomm`, `Amat_mul_self` | `Clifford.lean` |
| Lemma 2.2 | `trace_Gam_mul_B_pow` (for every exponent, unnormalized trace) | `Clifford.lean` |
| Definition 2.3 | `IsTwofold`, `WalkOK`, `twofoldWalks` | `Cube.lean` |
| Proposition 2.4 | `face_bound` (both sides multiplied by 2^d) | `Face.lean` |
| Parseval's identity | `sum_sq_walshCoeff` | `Fourier.lean` |
| Lemma 3.1 | `expect_subAvg_sq` | `Fourier.lean` |
| Proposition 3.2 | `factorial_mul_binomMoment_le` | `Average.lean` |
| Theorem 4.1 (Buchholz), as far as it is used | `pairSum_le`, `sum_even_words_le` | `Pairing*.lean`, `EvenWords.lean` |
| Proposition 4.2 | `trace_pow_le` (both sides multiplied by 2^n) | `Walks.lean` |
| Theorem 1.1 | `robust_sensitivity` | `Main.lean` |

For Proposition 4.2 the paper cites Buchholz's inequality. The Lean proof establishes the special bound needed for the matrices in the paper directly. Each matrix has nonnegative entries, and a closed walk on the cube uses every coordinate an even number of times. The proof bounds the trace sum for a single pairing, then sums over pairings. The general random-sign inequality for arbitrary real symmetric matrices is outside the scope of this formalization.

## Provenance

David Turturean coordinated the project. Claude Fable 5.2 generated the Lean formalization. The paper discloses how GPT-6.3-Astra and Claude Fable 5.2 contributed to the mathematical result and manuscript.

## License

The Lean project is released under the [Apache License 2.0](LICENSE). The paper on Hexagon retains its CC BY-SA 4.0 license.
