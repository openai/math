module

public import OAI.Analysis.Nash.Theory
public import OAI.Analysis.MatrixConnection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily
public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.MovingFrameTransversality

/-!
# Derivatives of comparison sections

A row section is Nash in its de Rham coordinates if its row multiplied by
the inverse comparison matrix is Nash. The comparison connection gives
the derivative formula in those coordinates and preserves this property
under iterated coordinate differentiation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Filter OAI.Analysis.Nash OAI.Analysis.MatrixConnection
open OAI.NumberTheory.Transcendence.MatrixAnalytic
open scoped Topology Matrix.Norms.Elementwise

variable {ι n e : Type} [Fintype e] [Fintype ι] [DecidableEq ι] {x : ι → ℂ}

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]

def coordinateDerivative (i : ι) (f : (ι → ℂ) → R) (x : ι → ℂ) :=
  fderiv ℂ f x (Pi.single i 1)

variable {f : (ι → ℂ) → R}

omit [Fintype ι] in
lemma iteratedCoordinateDerivative_cons (i w) (f : (ι → ℂ) → R) :
    iteratedCoordinateDerivative (i :: w) f = coordinateDerivative i (iteratedCoordinateDerivative w f) := rfl

variable [CompleteSpace R]

lemma analyticAt_coordinateDerivative (h : AnalyticAt ℂ f x) (i) :
    AnalyticAt ℂ (coordinateDerivative i f) x :=
  ((ContinuousLinearMap.apply (E := ι → ℂ) ℂ R (Pi.single i 1)).analyticAt _).comp h.fderiv

lemma analyticAt_iteratedCoordinateDerivative (h : AnalyticAt ℂ f x) (w) :
    AnalyticAt ℂ (iteratedCoordinateDerivative w f) x := by
  induction w with
  | nil => exact h
  | cons i w ih => exact analyticAt_coordinateDerivative ih i

end

variable [Fintype n]

omit [DecidableEq ι] in
private lemma nashAt_vecMul {v : (ι → ℂ) → n → ℂ} {M : (ι → ℂ) → Matrix n e ℂ}
    (h : NashAt x v) (a : NashAt x M) : NashAt x (fun y => v y ᵥ* M y) := by
  simpa only [mulVec_transpose] using a.transpose.mulVec h

variable [DecidableEq e]

section

variable {U : Set (ι → ℂ)} {P : ComparisonFamily U e} {v : (ι → ℂ) → e → ℂ}

def deRhamRow (P : ComparisonFamily U e) (v : (ι → ℂ) → e → ℂ) (x : ι → ℂ) := v x ᵥ* (P.comparisonMatrix x)⁻¹

def HasNashDeRhamRow (P : ComparisonFamily U e) (x : ι → ℂ) (v : (ι → ℂ) → e → ℂ) :=
  NashAt x (deRhamRow P v)

omit [Fintype ι] [DecidableEq ι] in
lemma deRhamRow_mul_comparisonMatrix : deRhamRow P v x ᵥ* P.comparisonMatrix x = v x := by
  rw [deRhamRow, vecMul_vecMul, nonsing_inv_mul (P.comparisonMatrix x) ((isUnit_iff_isUnit_det _).mp (P.comparison x).isUnit),
    vecMul_one]

omit [DecidableEq ι] in
lemma HasNashDeRhamRow.analyticAt (s : HasNashDeRhamRow P x v) (a : AnalyticAt ℂ P.comparisonMatrix x) :
    AnalyticAt ℂ v x := by
  simpa only [deRhamRow_mul_comparisonMatrix] using (NashAt.analyticAt s).matrix_vecMul a

lemma HasNashDeRhamRow.deRhamRow_coordinateDerivative (s : HasNashDeRhamRow P x v) (a : AnalyticAt ℂ P.comparisonMatrix x) (i) :
    deRhamRow P (coordinateDerivative i v) x =
      coordinateDerivative i (deRhamRow P v) x - deRhamRow P v x ᵥ* connection P.comparisonMatrix x (Pi.single i 1) := by
  have eq := FilteredFrameFamily.Transverse.vecMul_deriv (NashAt.differentiableAt s)
    a.differentiableAt (Pi.single i 1)
  simp only [deRhamRow_mul_comparisonMatrix] at eq
  change fderiv ℂ v x (Pi.single i 1) ᵥ* (P.comparisonMatrix x)⁻¹ = _
  rw [eq, connection_apply, vecMul_neg, sub_neg_eq_add,
    add_vecMul, vecMul_vecMul,
    mul_nonsing_inv (P.comparisonMatrix x) ((isUnit_iff_isUnit_det _).mp (P.comparison x).isUnit),
    vecMul_one, vecMul_vecMul]
  rfl

lemma HasNashDeRhamRow.of_coordinateDerivative (s : HasNashDeRhamRow P x v) (a : P.IsAnalytic) (hx : x ∈ U) (i : ι) :
    HasNashDeRhamRow P x (coordinateDerivative i v) := by
  have sm : NashAt x (coordinateDerivative i (deRhamRow P v)) := by
    refine NashAt.fderiv_apply (v := fun _ => Pi.single i 1) s (NashAt.pi (fun j => ?_))
    rw [Pi.single_apply]
    split <;> fun_prop (disch := sadef)
  refine (sm.sub (nashAt_vecMul s (a.conn hx i))).congr ?_
  filter_upwards [a.isOpen.mem_nhds hx, NashAt.eventually s] with y hy sy
  exact (HasNashDeRhamRow.deRhamRow_coordinateDerivative sy (a.analytic hy) i).symm

lemma HasNashDeRhamRow.of_iteratedCoordinateDerivative (s : HasNashDeRhamRow P x v) (a : P.IsAnalytic) (hx : x ∈ U) (w) :
    HasNashDeRhamRow P x (iteratedCoordinateDerivative w v) := by
  induction w with
  | nil => exact s
  | cons i w ih => exact ih.of_coordinateDerivative a hx i

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
