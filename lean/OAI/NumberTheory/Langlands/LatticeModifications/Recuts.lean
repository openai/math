module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic
import Mathlib.LinearAlgebra.Countable

/-!
# Recuts

Immutable real shifts for workers; Paper 4 `rates:design`.

We use a Følner scheme to implement the finite grids. Our recut
distributions tend to the exponential law of rate 1/2, and enjoy
*exact* translation matching along any shift from a fixed countable
subgroup (including log rational shifts), up to vanishing loss.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Shifts for which we make recut translates available. -/
def recutShift : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range
    (Sum.elim ((↑) : ℚ → ℝ) (fun q : ℚ => log q)))

instance : Countable recutShift := by unfold recutShift; infer_instance

lemma rat_mem_recutShift (q : ℚ) : (q : ℝ) ∈ recutShift :=
  Submodule.subset_span ⟨.inl q, rfl⟩

lemma log_rat_mem_recutShift (q : ℚ) : log q ∈ recutShift :=
  Submodule.subset_span ⟨.inr q, rfl⟩

lemma log_nat_mem_recutShift (n : ℕ) : log n ∈ recutShift := by
  simpa using log_rat_mem_recutShift n

namespace Speed

def recutEnum (i : ℕ) : ℝ :=
  (exists_surjective_nat recutShift).choose i

lemma exists_recutEnum {d : ℝ} (h : d ∈ recutShift) :
    ∃ i, recutEnum i = d := by
  obtain ⟨i, hi⟩ := (exists_surjective_nat recutShift).choose_spec ⟨d, h⟩
  exact ⟨i, congrArg Subtype.val hi⟩

def recutCombo {k : ℕ} (u : Fin k → Fin k) : ℝ :=
  ∑ i, (u i).val * recutEnum i

end Speed

namespace Micro

open Speed

variable (m : Micro)

/-- Finite grid of recuts. -/
def recuts : Finset ℝ :=
  Finset.univ.image fun x : Fin m.trunc × (Fin m.trunc → Fin m.trunc) =>
    Int.fract (recutCombo x.2) + x.1.val

lemma zero_mem_recuts : (0 : ℝ) ∈ m.recuts := by
  unfold recuts
  refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, ?_⟩
  simp [recutCombo]

abbrev Recut : Type := ↥m.recuts

instance : Inhabited m.Recut := ⟨⟨0, m.zero_mem_recuts⟩⟩

lemma recut_bounds {j : ℝ} (h : j ∈ m.recuts) :
    j ∈ Set.Ico 0 (m.trunc : ℝ) := by
  obtain ⟨⟨i,u⟩, -, rfl⟩ := Finset.mem_image.mp h
  refine ⟨add_nonneg (Int.fract_nonneg _) (by positivity), ?_⟩
  exact (add_lt_add_left (Int.fract_lt_one _) _).trans_le (by
    rw [add_comm]
    exact_mod_cast i.isLt)

lemma card_recuts_le : m.recuts.card ≤ m.trunc * m.trunc ^ m.trunc := by
  refine Finset.card_image_le.trans ?_
  simp

/-- Probability normalizer. -/
def probZ : ℝ := ∑ j ∈ m.recuts, exp (-j/2)

lemma probZ_pos : 0 < m.probZ :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨0, m.zero_mem_recuts⟩

positivity_by probZ _ using probZ_pos

/-- Share of width. -/
def prob (j : ℝ) : ℝ := exp (-j/2) / m.probZ

lemma prob_pos (j : ℝ) : 0 < m.prob j := by unfold prob; positivity

positivity_by prob _ _ using prob_pos

lemma prob_add (j d : ℝ) :
    m.prob (j+d) = m.prob j * exp (-d/2) := by
  rw [prob, prob, neg_add, add_div, exp_add]
  ring

lemma sum_prob : ∑ j ∈ m.recuts, m.prob j = 1 := by
  unfold prob
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  simp_rw [← div_eq_mul_inv]
  exact div_self m.probZ_pos.ne'

lemma prob_le {j : ℝ} (h : j ∈ m.recuts) : m.prob j ≤ 1 := by
  rw [← m.sum_prob]
  exact Finset.single_le_sum (fun i _ => (m.prob_pos i).le) h

/-- Mass with no translate (not counting recuts shifted below 0). -/
def lost (d : ℝ) : ℝ :=
  ∑ j ∈ m.recuts with 0 ≤ j + d ∧ j + d ∉ m.recuts, m.prob j

/-- Mass on [t,∞). -/
def recutTail (t : ℝ) : ℝ :=
  ∑ j ∈ m.recuts with t ≤ j, m.prob j

end Micro

end OAI.NumberTheory.Langlands.LatticeModifications
