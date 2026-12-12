module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsRotor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag

/-!
# Comparator sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open Matrix

variable {ι : Type}

def sheet (g h b : Matrix ι ι ℝ) := fromBlocks g (-g) b (h - b)

variable [Fintype ι] [DecidableEq ι]

lemma sheet_eq (g h b : Matrix ι ι ℝ) :
    sheet g h b = fromBlocks g 0 b h * diffMat ι ℝ := by
  rw [diffMat, fromBlocks_multiply]
  simp [sheet, sub_eq_add_neg, add_comm]

lemma sheet_unit {g h : Matrix ι ι ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (b) :
    (sheet g h b).det ≠ 0 := by simp [sheet_eq, hg, hh, det_ne]

local notation "small" => -Real.log (Real.sqrt 2)
local notation "big" => Real.log (Real.sqrt 2)

omit [Fintype ι] in
lemma sheet_rot :
    (Real.sqrt 2)⁻¹ • fromBlocks (1 : Matrix ι ι ℝ) (-1) 1 1 =
      sheet (dialMatrix ι small) (dialMatrix ι big) (dialMatrix ι small) := by
  have h : 0 < Real.sqrt 2 := by positivity
  have e : Real.sqrt 2 - (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ := by
    field_simp
    norm_num
  rw [sheet, dialMatrix_eq, dialMatrix_eq, Real.exp_neg, Real.exp_log h, ← sub_smul, e]
  ext (_|_) (_|_) <;> simp

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts] [FlagFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma sections {g h : Matrix ι ι ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (x y : StateSpace A t ι) (b : Matrix ι ι ℝ) :
    let z := (x.tensor y).act (sheet g h b)
    z.gradeQ = (x.lowOut y).act g ∧ z.gradeK = (x.highOut y).act h := by
  dsimp only
  rw [sheet_eq, act_mul (by simp [hg,hh]) det_ne, gradeQ_act hg hh, gradeK_act hg hh,
    whirl_low, whirl_high]
  exact ⟨rfl,rfl⟩

lemma section_out (x y : StateSpace A t ι) (b : Matrix ι ι ℝ) :
    let z := (x.tensor y).act
      (Matrix.fromBlocks 1 (-1) b (1 - b))
    z.gradeQ = x.lowOut y ∧ z.gradeK = x.highOut y := by
  have u : (1 : Matrix ι ι ℝ).det ≠ 0 := by simp
  simpa only [act_one,sheet] using sections u u x y b

lemma section_normalized (x y : StateSpace A t ι) :
    let z := (x.tensor y).act
      ((Real.sqrt 2)⁻¹ • Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-1) 1 1)
    z.gradeQ = x.normalizedLow y ∧ z.gradeK = x.normalizedHigh y := by
  rw [sheet_rot]
  exact sections (dialMatrix_det_ne _ _) (dialMatrix_det_ne _ _) x y _

lemma csection_out (x y : ComplexState A t ι) (b : Matrix ι ι ℂ) :
    let z := (x.ctensor y).label
      (Matrix.fromBlocks 1 (-1) b (1 - b))
    z.cgradeQ = x.lowOut y ∧ z.cgradeK = x.highOut y := by
  dsimp only
  unfold cgradeQ cgradeK label ctensor
  rw [realify_fromBlocks, realify_sub, realify_neg, realify_one, act_reindex,
    StateSpace.reindex_symm']
  · exact section_out x y (realify b)
  · exact sheet_unit (by simp) (by simp) _

lemma csection_normalized (x y : ComplexState A t ι) :
    let z := (x.ctensor y).label
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-1) 1 1)
    z.cgradeQ = x.normalizedLow y ∧ z.cgradeK = x.normalizedHigh y := by
  dsimp only
  unfold cgradeQ cgradeK label ctensor
  rw [realify_smul_real, realify_fromBlocks, realify_neg, realify_one,
    show ∀ (e : _ ≃ (ι ⊕ ι) × Bool) (g : Matrix ((ι × Bool) ⊕ (ι × Bool)) _ ℝ) (r : ℝ),
      r • Matrix.reindex e e g = Matrix.reindex e e (r • g) from fun _ _ _ => rfl, act_reindex, StateSpace.reindex_symm']
  · exact section_normalized x y
  rw [sheet_rot]
  exact sheet_unit (dialMatrix_det_ne _ _) (dialMatrix_det_ne _ _) _

end Rotor

theorem SectionLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts] [FlagFacts] : SectionLaw where
  section_out := Rotor.section_out
  section_normalized := Rotor.section_normalized
  csection_out := Rotor.csection_out
  csection_normalized := Rotor.csection_normalized

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
