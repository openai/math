module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contact simplex and gate bounds

The biases of the vertices have a common small positive slope on
every panel coordinate, plus (for non-default vertices) a main slope
on one coordinate. A comparison to a gate forces a whole bounded box
of coordinates. A chamber hit forces all coordinates even smaller,
so all the chunk bids are strictly cheaper than the gate.

The coordinates are to be read in *speed units*, after subtracting
a target time. We set the unit of time so that all tangential
thresholds are at most the main slope.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

/-- Interior simplex for contact, in speed units. -/
structure Simplex (A : Type*) [Fintype A] where
  /-- Main slope -/
  j : ℝ
  /-- Common slope (fraction of main) -/
  a : ℝ
  pos : 0 < j
  common : 0 < a
  small : a * Fintype.card A ≤ 1

namespace Simplex

variable {A : Type*} [Fintype A] (s : Simplex A)

def read (z : A → ℝ) (v : Option A) : ℝ := v.elim 0 z

def soon (z : A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (read z)

/-- Bias of a vertex. -/
def bias (z : A → ℝ) (v : Option A) : ℝ :=
  s.j * (s.a * ∑ i, z i + read z v)

/-- Barrier based on first failure, hence accessible even when
individual-depth tests fall outside the contact range. -/
def gate (z : A → ℝ) : ℝ :=
  s.j * (10 + 3 * soon z)

lemma soon_le (z : A → ℝ) (v) : soon z ≤ read z v :=
  Finset.inf'_le _ (Finset.mem_univ _)

lemma soon_nonpos (z : A → ℝ) : soon z ≤ 0 := soon_le z none

lemma bias_low (z : A → ℝ) (v : Option A) (i : A) :
    s.j * (2 * soon z + s.a * (z i - soon z)) ≤ s.bias z v := by
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  have h : z i - soon z ≤ ∑ k, (z k - soon z) :=
    Finset.single_le_sum (f := fun k => z k - soon z)
      (fun k _ => sub_nonneg.mpr (soon_le z (some k))) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h s.common.le, soon_le z v,
    mul_le_mul_of_nonpos_right s.small (soon_nonpos z)]

lemma gate_box {z : A → ℝ} {v : Option A} (h : s.bias z v ≤ s.gate z + 2*s.j) (i : A) :
    z i ∈ Set.Icc (-12) (12 / s.a) := by
  have hv := (s.bias_low z v i).trans h
  rw [gate, mul_comm 2 s.j, ← mul_add] at hv
  have hv' := le_of_mul_le_mul_left hv s.pos
  have lo : soon z ≤ z i := soon_le z (some i)
  constructor
  · linarith only [hv', lo, mul_nonneg s.common.le (sub_nonneg.mpr lo)]
  · rw [le_div_iff₀ s.common]
    linarith only [hv', soon_nonpos z,
      mul_nonpos_of_nonneg_of_nonpos s.common.le (soon_nonpos z)]


/-- All vertices have close biases implies small coordinates. -/
lemma near_box {z : A → ℝ} (h : ∀ v v', s.bias z v ≤ s.bias z v' + s.j)
    (i : A) : z i ∈ Set.Icc (-1) 1 := by
  have le (v v') : read z v ≤ read z v' + 1 := by
    apply le_of_mul_le_mul_left _ s.pos
    specialize h v v'
    unfold bias at h
    linarith only [h]
  have lo : 0 ≤ z i + 1 := le none (some i)
  have hi : z i ≤ 0 + 1 := le (some i) none
  constructor <;> linarith only [lo, hi]

lemma small_box {z : A → ℝ} (h : ∀ i, z i ∈ Set.Icc (-1) 1) :
    7*s.j ≤ s.gate z ∧ ∀ v, s.bias z v ∈ Set.Icc (-2*s.j) (2*s.j) := by
  have hh (v) : read z v ∈ Set.Icc (-1) 1 := by
    cases v with
    | none => change (0:ℝ) ∈ _; constructor <;> norm_num
    | some i => exact h i
  constructor
  · rw [gate, mul_comm 7]
    apply mul_le_mul_of_nonneg_left _ s.pos.le
    have : -1 ≤ soon z := Finset.le_inf' _ _ (fun v _ => (hh v).1)
    linarith only [this]

  intro v
  constructor
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ s.pos.le
    have lo : ∑ _ : A, (-1:ℝ) ≤ ∑ i, z i := Finset.sum_le_sum fun i _ => (h i).1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lo
    linarith only [s.small, mul_le_mul_of_nonneg_left lo s.common.le, (hh v).1]
  · rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ s.pos.le
    have hi : ∑ i, z i ≤ ∑ _ : A, (1:ℝ) := Finset.sum_le_sum fun i _ => (h i).2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hi
    linarith only [s.small, mul_le_mul_of_nonneg_left hi s.common.le, (hh v).2]


end Simplex
end OAI.NumberTheory.Langlands.LatticeModifications.Link
