module

public import Mathlib

@[expose] public section

/-!
# Ordered products of matrices along words

For a family `A : ι → Matrix m m R` and a word `w : Fin k → ι`, `wprod A w` is the product
`A (w 0) * A (w 1) * ⋯ * A (w (k-1))`.
-/

set_option linter.unusedSectionVars false

open Finset Matrix

namespace RobustSensitivity

variable {ι m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The ordered product `A (w 0) * A (w 1) * ⋯ * A (w (k-1))`. -/
def wprod {k : ℕ} (A : ι → Matrix m m R) (w : Fin k → ι) : Matrix m m R :=
  (List.ofFn fun j => A (w j)).prod

lemma wprod_eq_prod_map {k : ℕ} (A : ι → Matrix m m R) (w : Fin k → ι) :
    wprod A w = ((List.ofFn w).map A).prod := by
  simp [wprod, List.map_ofFn, Function.comp_def]

@[simp] lemma wprod_zero (A : ι → Matrix m m R) (w : Fin 0 → ι) : wprod A w = 1 := by
  simp [wprod]

lemma wprod_succ {k : ℕ} (A : ι → Matrix m m R) (w : Fin (k + 1) → ι) :
    wprod A w = A (w 0) * wprod A (fun j => w j.succ) := by
  simp [wprod, List.ofFn_succ]

lemma wprod_cons {k : ℕ} (A : ι → Matrix m m R) (i : ι) (w : Fin k → ι) :
    wprod A (Fin.cons i w : Fin (k + 1) → ι) = A i * wprod A w := by
  rw [wprod_succ]
  simp

lemma wprod_succ_last {k : ℕ} (A : ι → Matrix m m R) (w : Fin (k + 1) → ι) :
    wprod A w = wprod A (fun j => w j.castSucc) * A (w (Fin.last k)) := by
  unfold wprod
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]

lemma wprod_append {a b : ℕ} (A : ι → Matrix m m R) (u : Fin a → ι) (v : Fin b → ι) :
    wprod A (Fin.append u v) = wprod A u * wprod A v := by
  rw [wprod_eq_prod_map, wprod_eq_prod_map, wprod_eq_prod_map, List.ofFn_fin_append,
    List.map_append, List.prod_append]

/-- The power of a sum is the sum of the products along all words. -/
lemma sum_pow_eq_sum_wprod [Fintype ι] (A : ι → Matrix m m R) (k : ℕ) :
    (∑ i, A i) ^ k = ∑ w : Fin k → ι, wprod A w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => ι)) _ _ ?_
    rintro ⟨i, w⟩
    simp [Fin.consEquiv, wprod_cons]

/-- Scalars come out of a product along a word. -/
lemma wprod_smul {k : ℕ} (z : ι → R) (A : ι → Matrix m m R) (w : Fin k → ι) :
    wprod (fun i => z i • A i) w = (∏ j, z (w j)) • wprod A w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wprod_succ, wprod_succ, ih, Fin.prod_univ_succ, smul_mul_smul_comm]

/-- The power of a linear combination, expanded along words. -/
lemma sum_smul_pow_eq [Fintype ι] (z : ι → R) (A : ι → Matrix m m R) (k : ℕ) :
    (∑ i, z i • A i) ^ k = ∑ w : Fin k → ι, (∏ j, z (w j)) • wprod A w := by
  rw [sum_pow_eq_sum_wprod]
  exact Finset.sum_congr rfl fun w _ => wprod_smul z A w

/-- The trace of a product along a word does not change under a cyclic rotation of the word. -/
lemma trace_wprod_rotate {k : ℕ} (A : ι → Matrix m m R) (w : Fin (k + 1) → ι) :
    (wprod A (Fin.snoc (fun j : Fin k => w j.succ) (w 0) : Fin (k + 1) → ι)).trace
      = (wprod A w).trace := by
  rw [wprod_succ_last, wprod_succ A w, Matrix.trace_mul_comm]
  simp

/-- For symmetric matrices, the transpose of a product along a word is the product along the
reversed word. -/
lemma transpose_wprod {k : ℕ} (A : ι → Matrix m m R) (hA : ∀ i, (A i)ᵀ = A i) (w : Fin k → ι) :
    (wprod A w)ᵀ = wprod A (fun j => w j.rev) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wprod_succ, Matrix.transpose_mul, ih, hA, wprod_succ_last]
    simp [Fin.rev_castSucc, Fin.rev_last]

end RobustSensitivity
