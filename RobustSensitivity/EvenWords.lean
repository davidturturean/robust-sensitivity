module

public import Mathlib
public import RobustSensitivity.Cube
public import RobustSensitivity.PairingDefs
public import RobustSensitivity.Pairing

@[expose] public section

/-!
# The sum over even words

For real symmetric matrices `A i` such that the trace of every product along a word of length
`2d` is nonnegative, the sum of these traces over the even words is at most
`(2d-1)‼ * trace ((∑ i, A i ^ 2) ^ d)`.

The proof is an induction on the number of fixed points of an involution `σ` of the positions.
For such a `σ`, `evenSum A σ` is the sum of the traces over the words that are compatible with
`σ` and in which every letter occurs an even number of times among the fixed points of `σ`.
Pairing a fixed point `q` with another fixed point `r` (`pairUp σ q r`) removes two fixed
points, and every word counted for `σ` is counted for at least one `pairUp σ q r`.
-/

open Finset Matrix
open scoped BigOperators Nat

namespace RobustSensitivity

/-! ## Words that are even on a set of positions -/

/-- Every letter occurs an even number of times in `w` among the positions of `Q`. -/
def EvenOn {ι : Type*} [DecidableEq ι] {k : ℕ} (Q : Finset (Fin k)) (w : Fin k → ι) : Prop :=
  ∀ i, Even #{p ∈ Q | w p = i}

instance {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (Q : Finset (Fin k)) (w : Fin k → ι) :
    Decidable (EvenOn Q w) := by
  unfold EvenOn; infer_instance

lemma evenOn_empty {ι : Type*} [DecidableEq ι] {k : ℕ} (w : Fin k → ι) :
    EvenOn (∅ : Finset (Fin k)) w := by
  intro i
  simp

lemma evenOn_univ_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (w : Fin k → ι) :
    EvenOn (Finset.univ : Finset (Fin k)) w ↔ IsEvenWord w :=
  Iff.rfl

/-- The pointwise step: if `w` is even on `Q` and `q ∈ Q`, then the letter at `q` occurs at
another position `r` of `Q`, and `w` is even on `Q` without `q` and `r`. -/
lemma exists_partner {ι : Type*} [DecidableEq ι] {k : ℕ} {Q : Finset (Fin k)} {w : Fin k → ι}
    (hev : EvenOn Q w) {q : Fin k} (hq : q ∈ Q) :
    ∃ r ∈ Q.erase q, w r = w q ∧ EvenOn (Q \ {q, r}) w := by
  have h1 : q ∈ ({p ∈ Q | w p = w q} : Finset (Fin k)) := by simp [hq]
  have h2 : 1 < #{p ∈ Q | w p = w q} := by
    have h0 : 0 < #{p ∈ Q | w p = w q} := Finset.card_pos.2 ⟨q, h1⟩
    obtain ⟨c, hc⟩ := hev (w q)
    omega
  obtain ⟨r, hr, hrq⟩ := Finset.exists_mem_ne h2 q
  have hr' := mem_filter.1 hr
  refine ⟨r, mem_erase.2 ⟨hrq, hr'.1⟩, hr'.2, ?_⟩
  intro i
  have hfil : ({p ∈ Q \ {q, r} | w p = i} : Finset (Fin k)) = {p ∈ Q | w p = i} \ {q, r} := by
    ext p
    simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [hfil]
  by_cases hi : i = w q
  · subst hi
    have hsub : ({q, r} : Finset (Fin k)) ⊆ {p ∈ Q | w p = w q} := by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact h1
      · rw [mem_singleton.1 hp]; exact hr
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair (Ne.symm hrq)] at hcard
    have he := hev (w q)
    rw [← hcard] at he
    exact (Nat.even_add.1 he).2 even_two
  · have hdis : ({p ∈ Q | w p = i} : Finset (Fin k)) \ {q, r} = {p ∈ Q | w p = i} := by
      refine Finset.sdiff_eq_self_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro p hp hp'
      have hpi := (mem_filter.1 hp).2
      rcases mem_insert.1 hp' with rfl | hp'
      · exact hi hpi.symm
      · rw [mem_singleton.1 hp'] at hpi
        exact hi (hpi.symm.trans hr'.2)
    rw [hdis]
    exact hev i

/-! ## Fixed points, and pairing up two of them -/

/-- The set of fixed points of a map of the positions. -/
def fixSet {k : ℕ} (σ : Fin k → Fin k) : Finset (Fin k) := {p | σ p = p}

@[simp] lemma mem_fixSet {k : ℕ} {σ : Fin k → Fin k} {p : Fin k} : p ∈ fixSet σ ↔ σ p = p := by
  simp [fixSet]

lemma fixSet_id {k : ℕ} : fixSet (id : Fin k → Fin k) = Finset.univ := by
  ext p
  simp

/-- The map that exchanges `q` and `r` and agrees with `σ` elsewhere. -/
def pairUp {k : ℕ} (σ : Fin k → Fin k) (q r : Fin k) : Fin k → Fin k :=
  fun p => if p = q then r else if p = r then q else σ p

lemma pairUp_invol {k : ℕ} {σ : Fin k → Fin k} (hσ : ∀ p, σ (σ p) = p) {q r : Fin k}
    (hq : σ q = q) (hr : σ r = r) (hrq : r ≠ q) (p : Fin k) :
    pairUp σ q r (pairUp σ q r p) = p := by
  unfold pairUp
  by_cases h1 : p = q
  · subst h1
    simp [hrq]
  · by_cases h2 : p = r
    · subst h2
      simp [h1]
    · have h3 : σ p ≠ q := fun h => h1 (by rw [← hσ p, h, hq])
      have h4 : σ p ≠ r := fun h => h2 (by rw [← hσ p, h, hr])
      simp [h1, h2, h3, h4, hσ]

lemma fixSet_pairUp {k : ℕ} (σ : Fin k → Fin k) {q r : Fin k} (hrq : r ≠ q) :
    fixSet (pairUp σ q r) = fixSet σ \ {q, r} := by
  ext p
  simp only [mem_fixSet, pairUp, mem_sdiff, mem_insert, mem_singleton]
  by_cases h1 : p = q
  · subst h1
    simp [hrq]
  · by_cases h2 : p = r
    · subst h2
      simp [h1, Ne.symm h1]
    · simp [h1, h2]

lemma card_fixSet_pairUp {k : ℕ} {σ : Fin k → Fin k} {q r : Fin k}
    (hq : σ q = q) (hr : σ r = r) (hrq : r ≠ q) :
    #(fixSet (pairUp σ q r)) + 2 = #(fixSet σ) := by
  have hsub : ({q, r} : Finset (Fin k)) ⊆ fixSet σ := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact mem_fixSet.2 hq
    · rw [mem_singleton.1 hp]; exact mem_fixSet.2 hr
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair (Ne.symm hrq)] at hcard
  rw [fixSet_pairUp σ hrq]
  exact hcard

lemma compat_pairUp {ι : Type*} {k : ℕ} {σ : Fin k → Fin k} {q r : Fin k} {w : Fin k → ι}
    (hc : Compat σ w) (h : w r = w q) : Compat (pairUp σ q r) w := by
  intro p
  unfold pairUp
  by_cases h1 : p = q
  · subst h1
    simp [h]
  · by_cases h2 : p = r
    · subst h2
      simp [h1, h]
    · simp [h1, h2, hc p]

/-! ## The sums `evenSum` -/

section Sums

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- The sum of the traces over the words that are compatible with `σ` and even on the fixed
points of `σ`. -/
noncomputable def evenSum (A : ι → Matrix m m ℝ) {k : ℕ} (σ : Fin k → Fin k) : ℝ :=
  ∑ w : Fin k → ι, if Compat σ w ∧ EvenOn (fixSet σ) w then (wprod A w).trace else 0

/-- One step of the induction: pair the fixed point `q` with each of the other fixed points. -/
lemma evenSum_le_sum (A : ι → Matrix m m ℝ) {k : ℕ}
    (hpos : ∀ w : Fin k → ι, 0 ≤ (wprod A w).trace) (σ : Fin k → Fin k) {q : Fin k}
    (hq : σ q = q) :
    evenSum A σ ≤ ∑ r ∈ (fixSet σ).erase q, evenSum A (pairUp σ q r) := by
  unfold evenSum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  have hnn : ∀ r ∈ (fixSet σ).erase q, 0 ≤
      (if Compat (pairUp σ q r) w ∧ EvenOn (fixSet (pairUp σ q r)) w then (wprod A w).trace
        else 0) := by
    intro r _
    split_ifs
    · exact hpos w
    · exact le_rfl
  by_cases h : Compat σ w ∧ EvenOn (fixSet σ) w
  · rw [ite_eq_left h]
    obtain ⟨r, hr, hwr, hev⟩ := exists_partner h.2 (mem_fixSet.2 hq)
    have hrq : r ≠ q := (mem_erase.1 hr).1
    have hcond : Compat (pairUp σ q r) w ∧ EvenOn (fixSet (pairUp σ q r)) w :=
      ⟨compat_pairUp h.1 hwr, by rw [fixSet_pairUp σ hrq]; exact hev⟩
    calc (wprod A w).trace
        = (if Compat (pairUp σ q r) w ∧ EvenOn (fixSet (pairUp σ q r)) w then (wprod A w).trace
            else 0) := (ite_eq_left hcond).symm
      _ ≤ _ := Finset.single_le_sum (f := fun r =>
            if Compat (pairUp σ q r) w ∧ EvenOn (fixSet (pairUp σ q r)) w then (wprod A w).trace
              else 0) hnn hr
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg hnn

/-- The right side of the bound is nonnegative. -/
lemma trace_sum_sq_pow_nonneg (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i) (d : ℕ)
    (hpos : ∀ w : Fin (d + d) → ι, 0 ≤ (wprod A w).trace) :
    0 ≤ ((∑ i, A i ^ 2) ^ d).trace := by
  have hp : IsPairing (Fin.rev : Fin (d + d) → Fin (d + d)) := by
    refine ⟨Fin.rev_rev, fun p hp => ?_⟩
    have h := congrArg Fin.val hp
    rw [Fin.val_rev] at h
    omega
  refine le_trans ?_ (pairSum_le A hA d Fin.rev hp)
  unfold pairSum
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact hpos w
  · exact le_rfl

lemma doubleFactorial_step (n : ℕ) : (n + 1)‼ = (n + 1) * (n - 1)‼ := by
  cases n with
  | zero => simp
  | succ n => exact Nat.doubleFactorial_add_two n

/-- The bound for an involution with `n` fixed points. -/
lemma evenSum_le (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i) (d : ℕ)
    (hpos : ∀ w : Fin (d + d) → ι, 0 ≤ (wprod A w).trace) (n : ℕ) :
    ∀ σ : Fin (d + d) → Fin (d + d), (∀ p, σ (σ p) = p) → #(fixSet σ) = n →
      evenSum A σ ≤ ((n - 1)‼ : ℝ) * ((∑ i, A i ^ 2) ^ d).trace := by
  have hT := trace_sum_sq_pow_nonneg A hA d hpos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hσ hn
    rcases Nat.eq_zero_or_pos n with h0 | hn0
    · -- no fixed point: `σ` is a pairing
      subst h0
      have hfix : fixSet σ = ∅ := Finset.card_eq_zero.1 hn
      have hp : IsPairing σ := by
        refine ⟨hσ, fun p hp => ?_⟩
        have hmem : p ∈ fixSet σ := mem_fixSet.2 hp
        rw [hfix] at hmem
        exact Finset.notMem_empty p hmem
      have hE : evenSum A σ = pairSum A σ := by
        unfold evenSum pairSum
        refine Finset.sum_congr rfl fun w _ => ?_
        have hev : EvenOn (fixSet σ) w := by rw [hfix]; exact evenOn_empty w
        exact if_congr (and_iff_left hev) rfl rfl
      rw [hE]
      simpa using pairSum_le A hA d σ hp
    · -- at least one fixed point `q`
      obtain ⟨q, hqmem⟩ : (fixSet σ).Nonempty := Finset.card_pos.1 (by omega)
      have hq : σ q = q := mem_fixSet.1 hqmem
      refine (evenSum_le_sum A hpos σ hq).trans ?_
      have hstep : ∀ r ∈ (fixSet σ).erase q,
          evenSum A (pairUp σ q r) ≤ ((n - 2 - 1)‼ : ℝ) * ((∑ i, A i ^ 2) ^ d).trace := by
        intro r hr
        have hrq : r ≠ q := (mem_erase.1 hr).1
        have hr' : σ r = r := mem_fixSet.1 (mem_erase.1 hr).2
        have hcard := card_fixSet_pairUp hq hr' hrq
        exact ih (n - 2) (by omega) (pairUp σ q r) (pairUp_invol hσ hq hr' hrq) (by omega)
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hqmem, hn, nsmul_eq_mul]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rcases n' with _ | n'
      · simpa using hT
      · have h1 : n' + 1 + 1 - 1 = n' + 1 := by omega
        have h2 : n' + 1 + 1 - 2 - 1 = n' - 1 := by omega
        rw [h1, h2, doubleFactorial_step n']
        push_cast
        exact le_of_eq (by ring)

end Sums

/-- The bound for the sum over even words. -/
theorem sum_even_words_le {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i)ᵀ = A i) (d : ℕ)
    (hpos : ∀ w : Fin (d + d) → ι, 0 ≤ (wprod A w).trace) :
    ∑ w : Fin (d + d) → ι, (if IsEvenWord w then (wprod A w).trace else 0)
      ≤ ((2 * d - 1)‼ : ℝ) * ((∑ i, A i ^ 2) ^ d).trace := by
  have h := evenSum_le A hA d hpos (d + d) id (fun _ => rfl) (by simp [fixSet_id])
  have hE : evenSum A (id : Fin (d + d) → Fin (d + d))
      = ∑ w : Fin (d + d) → ι, (if IsEvenWord w then (wprod A w).trace else 0) := by
    unfold evenSum
    refine Finset.sum_congr rfl fun w _ => ?_
    have hc : Compat (id : Fin (d + d) → Fin (d + d)) w := fun _ => rfl
    have hiff : (Compat (id : Fin (d + d) → Fin (d + d)) w ∧ EvenOn (fixSet id) w)
        ↔ IsEvenWord w := by
      rw [fixSet_id, evenOn_univ_iff]
      exact and_iff_right hc
    exact if_congr hiff rfl rfl
  have h2 : 2 * d - 1 = d + d - 1 := by omega
  rw [← hE, h2]
  exact h

end RobustSensitivity
