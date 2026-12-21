module

public import Mathlib

@[expose] public section

/-!
# Monomial matrices

`mono φ c` is the square matrix that sends the basis vector `δ_u` to `c u • δ_(φ u)`. All the
matrices of the paper (the Clifford matrices `γ_i`, their sensitive and insensitive parts, the
diagonal matrices and the adjacency matrices `M_i`) are of this form, and products of such
matrices are again of this form.
-/

set_option linter.unusedSectionVars false

open Finset Matrix

namespace RobustSensitivity

section basic

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- The matrix that sends the basis vector `δ_u` to `c u • δ_(φ u)`. -/
def mono (φ : α → α) (c : α → R) : Matrix α α R :=
  Matrix.of fun v u => if v = φ u then c u else 0

@[simp] lemma mono_apply (φ : α → α) (c : α → R) (v u : α) :
    mono φ c v u = if v = φ u then c u else 0 := rfl

lemma mono_mul_mono (φ ψ : α → α) (c e : α → R) :
    mono φ c * mono ψ e = mono (φ ∘ ψ) (fun u => c (ψ u) * e u) := by
  ext v u
  simp only [Matrix.mul_apply, mono_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (ψ u)]
  · by_cases h : v = φ (ψ u) <;> simp [h]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mono_id_one : mono (id : α → α) (fun _ => (1 : R)) = 1 := by
  ext v u
  simp [Matrix.one_apply]

lemma mono_id (c : α → R) : mono id c = Matrix.diagonal c := by
  ext v u
  by_cases h : v = u
  · subst h; simp
  · simp [h]

lemma mono_add (φ : α → α) (c e : α → R) :
    mono φ c + mono φ e = mono φ (fun u => c u + e u) := by
  ext v u
  by_cases h : v = φ u <;> simp [h]

lemma mono_sub (φ : α → α) (c e : α → R) :
    mono φ c - mono φ e = mono φ (fun u => c u - e u) := by
  ext v u
  by_cases h : v = φ u <;> simp [h]

lemma mono_neg (φ : α → α) (c : α → R) : -mono φ c = mono φ (fun u => -c u) := by
  ext v u
  by_cases h : v = φ u <;> simp [h]

lemma smul_mono (r : R) (φ : α → α) (c : α → R) :
    r • mono φ c = mono φ (fun u => r * c u) := by
  ext v u
  by_cases h : v = φ u <;> simp [h]

lemma trace_mono (φ : α → α) (c : α → R) :
    (mono φ c).trace = ∑ u, if u = φ u then c u else 0 := rfl

lemma transpose_mono (φ : α → α) (hφ : Function.Involutive φ) (c : α → R) :
    (mono φ c)ᵀ = mono φ (fun u => c (φ u)) := by
  ext v u
  simp only [Matrix.transpose_apply, mono_apply]
  by_cases h : u = φ v
  · have h' : v = φ u := by rw [h, hφ v]
    simp [h, hφ v]
  · have h' : ¬ v = φ u := fun hv => h (by rw [hv, hφ u])
    simp [h, h']

end basic

section list

variable {α R ι : Type*} [CommRing R] (φ : ι → α → α) (c : ι → α → R)

/-- The point reached from `u` by applying `φ i` for the letters `i` of the list, the last
letter first. -/
def lpath : List ι → α → α
  | [], u => u
  | i :: l, u => φ i (lpath l u)

/-- The coefficient picked up along `lpath`. -/
def lcoef : List ι → α → R
  | [], _ => 1
  | i :: l, u => c i (lpath φ l u) * lcoef l u

@[simp] lemma lpath_nil (u : α) : lpath φ [] u = u := rfl
@[simp] lemma lpath_cons (i : ι) (l : List ι) (u : α) :
    lpath φ (i :: l) u = φ i (lpath φ l u) := rfl
@[simp] lemma lcoef_nil (u : α) : lcoef φ c [] u = 1 := rfl
@[simp] lemma lcoef_cons (i : ι) (l : List ι) (u : α) :
    lcoef φ c (i :: l) u = c i (lpath φ l u) * lcoef φ c l u := rfl

/-- A product of monomial matrices is a monomial matrix. -/
lemma prod_map_mono [Fintype α] [DecidableEq α] (l : List ι) :
    (l.map fun i => mono (φ i) (c i)).prod = mono (lpath φ l) (lcoef φ c l) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact mono_id_one.symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, mono_mul_mono]
    rfl

end list

end RobustSensitivity
