module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-!
# Base change on frames

A cartesian Along induces a base change map on frames, preserving periods
and natural realizations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence
open Cell

variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ} {n : Type}
  {f : Along Y X (Sp.map u)} (hf : f.IsCart) (h : t.comp u = s)

namespace Cell.Frames

variable (a : X.Frames s i n)

-- bind a before hf, h for dot notation readability
section

variable [Geo.DRComparison]

/-- Base change frames along a cartesian cell map. -/
def along (a : X.Frames s i n) (hf : f.IsCart) (h : t.comp u = s) : Y.Frames t i n where
  b := a.b.map (hf.pullBEquiv ℚ i (Geo.hol_pt_comp h))
  d := (hf.isBC_pullD t i).basis a.d

@[simp] lemma along_b (j) :
    (a.along hf h).b j = f.pullB ℚ i (Geo.hol_pt_comp h) (a.b j) := by
  rw [along, Module.Basis.map_apply]
  rfl

@[simp] lemma along_d (j) :
    (a.along hf h).d j = f.pullD i (a.d j) :=
  (hf.isBC_pullD t i).basis_apply a.d j

variable [DecidableEq n] [Fintype n]

lemma pullMat_along : f.pullMat h a.b (a.along hf h).b = 1 := by
  rw [Along.pullMat, LinearMap.toMatrixOver, LinearMap.toMatrix_eq_basisToMatrix,
    Function.comp_def, ← funext (along_b hf h a), Module.Basis.toMatrix_self]
  exact Matrix.map_one _ (map_zero (algebraMap ℚ ℂ)) (map_one _)

omit [Fintype n] in
lemma pullDMat_along : f.pullDMat a.d (a.along hf h).d = 1 := by
  rw [Along.pullDMat, ← funext (along_d hf h a), Module.Basis.toMatrix_self]

end

variable [Geo.Comparison] [DecidableEq n] [Fintype n]

lemma along_period : (a.along hf h).period = a.period := by
  have e := period_along f h a (a.along hf h)
  rw [pullDMat_along, pullMat_along, Matrix.map_one _ (map_zero t) (map_one t),
    Matrix.one_mul, Matrix.mul_one] at e
  exact Units.ext e.symm

end Cell.Frames

namespace MumfordTate.FrameRule.Natural

variable [Geo.Comparison] [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I}

lemma obj_along (hR : R.Natural) (ht : LandsIn t K)
    (a : X.Frames s i n) :
    R.obj (a.along hf h) = R.obj a := by
  refine Groups.RSys.ext (a.along_period hf h) (funext fun j => ?_)
  have e := (hR.along ht f h a (a.along hf h)).comm j
  rw [Frames.pullMat_along, Matrix.one_mul, Matrix.mul_one] at e
  exact Units.ext e.symm

end MumfordTate.FrameRule.Natural
end OAI.NumberTheory.Transcendence
