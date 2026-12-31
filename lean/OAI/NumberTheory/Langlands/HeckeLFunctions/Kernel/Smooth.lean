module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Regular
public import OAI.NumberTheory.Langlands.Harmonic.ScalarGraph
public import OAI.NumberTheory.Langlands.MotionMeasure
public import OAI.NumberTheory.Langlands.Cyl

/-!
# Smooth regularized scalar diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
/-- Local analytic part of regularization. -/
class LocalReg : Prop where
  prescription {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {b : C_c(TimeGroup K, E)} (hb : CylTest b) :
    (∀ x, OK x b) ∧
    Continuous (fun x => bar x b) ∧ HasCompactSupport (fun x => bar x b)

variable [LocalReg K]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem ok {b : C_c(TimeGroup K, E)} (hb : CylTest b) : ∀ x, OK x b :=
  (LocalReg.prescription hb).1

def localDiag (b : C_c(TimeGroup K, E)) (hb : CylTest b) : C_c(PlacePt K, E) where
  toFun x := bar x b
  continuous_toFun := (LocalReg.prescription hb).2.1
  hasCompactSupport' := (LocalReg.prescription hb).2.2

lemma localDiag_apply (b : C_c(TimeGroup K, E)) (hb : CylTest b) (x) :
    localDiag b hb x = bar x b := rfl

end

variable (K) in
def deg : C_c(PlacePt K, ℂ) →ₗ[ℂ] ℂ where
  toFun u := ∫ x, u x ∂placeMeasure K
  map_add' u v := integral_add (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
    (v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport)
  map_smul' c _ := integral_smul c _

omit [HasContact K] [LocalReg K] in
lemma deg_eq (u) : deg K u = ∫ x, u x ∂placeMeasure K := rfl


variable (H : Harmonic K)

/-- Calibration and smoothing input for the regularized diagonal. -/
structure Calibration : Prop where
  smooth {b : C_c(TimeGroup K, ℂ)} : CylTest b → Schatten.IsTraceClass (graphOp H b)
  trace (b : C_c(TimeGroup K, ℂ)) (hb : CylTest b) :
    H.graphSTr b = deg K (localDiag b hb)

variable {H} [Nontrivial H] {b : C_c(TimeGroup K, ℂ)} {w : H.R 2}

omit [Nontrivial H] in
lemma reg_exists (t : H.MixedTrace) (c : Calibration H) (hb : CylTest b) :
    ∃ w, H.KernelGraph b w :=
  (H.exists_kernelGraph_iff t _).2 (c.smooth hb)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [LocalReg K] in
lemma pull_dd (hw : H.KernelGraph b w) :
    H.pullR dd w = H.graphSTr b • H.ornt := by
  have hom : H.unary.gr.Homog 2 (H.pullR dd w) := (H.pullR dd).homog hw.homog
  rw [← hw.diagonal, H.smul_ornt]
  exact ((H.gradeIn_out 2 _).trans hom.proj_self).symm

/-- Regularized diagonal compares graph and pulled-back class. -/
theorem reg_diagonal (c : Calibration H) (hb : CylTest b) (hw : H.KernelGraph b w) :
    H.pullR dd w = deg K (localDiag b hb) • H.e (0 : Fin 1) := by
  rw [← c.trace]
  exact pull_dd hw

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
