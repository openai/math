module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Compatibility of periods with pull and shift

Hence in realization systems, `dR` of such a matrix is the map
in de Rham cohomology.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Cell Groups

variable [Geo.Comparison]
variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i j d : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

namespace Cell.Frames

@[instance] theorem PeriodBC.assemblyStep : PeriodBC where
  bc X s i := isBC_period X s i

instance : Existence := Existence.assemblyStep

lemma period_along (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    (f.pullDMat a.d b.d).map t * a.period.val =
      b.period.val * f.pullMat h a.b b.b := by
  symm
  refine (a.expresses_period.map (f.pullB ℂ i (Geo.hol_pt_comp h))).square b.expresses_period
    (expresses_along f h a b) ?_ b.formsBasis_dc.linearIndependent
  exact ((Expresses.basis b.d _).mapₛₗ (Y.period t i)).congr_left fun _ => f.period_pullD i h _

lemma period_pull {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : X.Frames s i m) (b : Y.Frames s i n) :
    LinearMap.toMatrixOver s a.d b.d (pullD i f) * a.period.val =
      b.period.val * pullMat s f a.b b.b := by
  rw [LinearMap.toMatrixOver, ← Along.pullDMat_vert, ← Along.pullMat_vert]
  exact period_along ..

lemma period_change (a : X.Frames s i m) (b : X.Frames s i n) :
    (b.d.toMatrix a.d).map s * a.period.val =
      b.period.val * (b.b.toMatrix a.b).map (algebraMap ℚ ℂ) := by
  have h := period_pull (𝟙 X) a b
  rw [LinearMap.toMatrixOver, pullMat, LinearMap.toMatrixOver, pullD_id, pullB, pullS_id,
    LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_eq_basisToMatrix] at h
  exact h

lemma period_shift (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    LinearMap.toMatrixOver s a.d b.d (X.shiftD h).toLinearMap * a.period.val =
      b.period.val * shiftMat s h a.b b.b := by
  symm
  refine (a.expresses_period.map (X.shiftB _ ℂ h).toLinearMap).square b.expresses_period
    (expresses_shift h a b) ?_ b.formsBasis_dc.linearIndependent
  exact ((Expresses.toMatrix a.d b.d _).mapₛₗ (X.period s j)).congr_left
    fun _ => X.period_shiftD s h _

end Cell.Frames

namespace MumfordTate.FrameRule

variable {K : IntermediateField ℚ ℂ} {I : Type*} (R : FrameRule K I)

lemma dR_along (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    (R.obj a).dR (R.obj b) (f.pullMat h a.b b.b) = (f.pullDMat a.d b.d).map t :=
  (RSys.dR_eq_iff ..).mpr (Frames.period_along ..)

lemma dR_pull {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : X.Frames s i m) (b : Y.Frames s i n) :
    (R.obj a).dR (R.obj b) (pullMat s f a.b b.b) =
      LinearMap.toMatrixOver s a.d b.d (pullD i f) :=
  (RSys.dR_eq_iff ..).mpr (Frames.period_pull ..)

lemma dR_change (a : X.Frames s i m) (b : X.Frames s i n) :
    (R.obj a).dR (R.obj b) ((b.b.toMatrix a.b).map (algebraMap ℚ ℂ)) =
      (b.d.toMatrix a.d).map s :=
  (RSys.dR_eq_iff ..).mpr (Frames.period_change ..)

lemma dR_shift (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    (R.obj a).dR (R.obj b) (shiftMat s h a.b b.b) =
      LinearMap.toMatrixOver s a.d b.d (X.shiftD h).toLinearMap :=
  (RSys.dR_eq_iff ..).mpr (Frames.period_shift ..)

end MumfordTate.FrameRule
end OAI.NumberTheory.Transcendence
