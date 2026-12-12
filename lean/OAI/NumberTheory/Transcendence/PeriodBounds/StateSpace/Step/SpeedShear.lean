module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Shear displacement

*Arithmetic estimates* §E.6, as manuscript. Cf. previous shear rescaling, e.g.,
PeriodRelations Crown.Leak.Shear boost_shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace MaxwellSpeed

variable [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts] [DialFacts] [DefectFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

open Matrix

lemma slip {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized) {r : ℝ} {g : Matrix ι ι ℝ}
    (hg : g = 0 ∨ (g.det ≠ 0 ∧ 0 < r ∧ x.act g = x.dial (Real.log r))) :
    dist ((x.tensor x).act (fromBlocks 1 g 0 1)) (x.tensor x) ^ 2 ≤
      Nat.card ι * t.width ^ 2 * Real.log (1 + r ^ 2) := by
  rcases hg with rfl | ⟨hg,hr,eq⟩
  · simp [act_one]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  let f : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 0 g
  have hf : f.det ≠ 0 := by simp [f,hg]
  have E : f * fromBlocks 1 g 0 1 = fromBlocks 1 1 0 1 * f := by
    simp [f, fromBlocks_multiply]
  rw [← (isometry_act hf).dist_eq, push E (by simp) hf]
  rw [act_tensor (by simp) hg, act_one, eq]
  refine (shear_dist_sq h (localized_dial _ h)).trans ?_
  have d := RMaxwell_D_dial hx h 0 (Real.log r)
  simp [dial_zero, two_mul, Real.exp_add, Real.exp_log hr, ← sq] at d
  rw [d, Real.log_sqrt (by positivity), Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

lemma RMaxwell_shear_act_upper {x : StateSpace A t ι}
      (hx : x.RMaxwell) (h : x.Localized) (z : ℝ) :
    dist ((x.tensor x).act (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.tensor x) ^ 2 ≤
      Nat.card ι * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  apply slip hx h
  by_cases e : z = 0
  · left; simp [e]
  · right; exact ⟨by simp [e], norm_pos_iff.mpr e, hx.scalar e⟩

variable [TensorFacts]

omit [MaxwellFacts] [ComparatorFacts] [GradeFacts] [DialFacts] [DefectFacts] in
lemma switchSlip (x : StateSpace A t ι) (g : Matrix ι ι ℝ) :
    dist ((x.tensor x).act (fromBlocks 1 0 g 1)) (x.tensor x) =
      dist ((x.tensor x).act (fromBlocks 1 g 0 1)) (x.tensor x) := by
  rw [← (isometry_reindex (Equiv.sumComm ι ι)).dist_eq,
    ← act_reindex (by simp), tensor_comm]
  simp

lemma RMaxwell_shear_act_lower {x : StateSpace A t ι}
      (hx : x.RMaxwell) (h : x.Localized) (z : ℝ) :
    dist ((x.tensor x).act (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.tensor x) ^ 2 ≤
      Nat.card ι * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  rw [switchSlip]
  exact RMaxwell_shear_act_upper hx h z

omit [TensorFacts] in
lemma cslip {x : ComplexState A t ι} (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.tensor x).act (fromBlocks 1 (realify (z • 1)) 0 1)) (x.tensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  apply slip hx.real h
  by_cases e : z = 0
  · left; simp [e, realify_zero]
  · right; exact ⟨realify_det_ne (by simp [e]), norm_pos_iff.mpr e, hx.scalar e⟩

lemma Maxwell_shear_label_upper {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).label (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  rw [ctensor, label, realify_fromBlocks, realify_one, realify_zero,
    act_reindex (by simp), (isometry_reindex _).dist_eq]
  exact cslip hx h z

lemma Maxwell_shear_label_lower {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).label (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  rw [ctensor, label, realify_fromBlocks, realify_one, realify_zero,
    act_reindex (by simp), (isometry_reindex _).dist_eq, switchSlip]
  exact cslip hx h z

variable [ComplexFacts]

lemma Maxwell_shear_wire_upper {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).wire (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  rw [wire_eq_label, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ Iff.rfl, fromBlocks_transpose]
  simpa using Maxwell_shear_label_lower hx h (-z)

lemma Maxwell_shear_wire_lower {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).wire (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2) := by
  rw [wire_eq_label, inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ Iff.rfl, fromBlocks_transpose]
  simpa using Maxwell_shear_label_upper hx h (-z)

end MaxwellSpeed

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
