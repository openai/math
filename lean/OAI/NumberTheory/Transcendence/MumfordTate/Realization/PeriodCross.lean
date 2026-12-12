module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CrossD
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodCross
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! # Cross product compatibility of periods -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module

namespace OAI.NumberTheory.Transcendence
open Cell Groups

variable {k : Type} [Field k] {s : k →+* ℂ} {X Y : Cell (SchFT k)}
  {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [Fintype n]
  {i j d : ℤ} (h : i+j=d)

abbrev Cell.crossDMat (a : Basis l k (X.HD i)) (b : Basis m k (Y.HD j))
    (c : Basis n k ((X ⊗ Y).HD d)) :=
  LinearMap.toMatrix (a.tensorProduct b) c (TensorProduct.lift (crossD h))

variable [Geo.Comparison] [DecidableEq n]
  (a : X.Frames s i l) (b : Y.Frames s j m) (c : (X ⊗ Y).Frames s d n)

lemma Cell.Frames.period_cross :
    (crossDMat h a.d b.d c.d).map s * (glTens (a.period, b.period)).val =
      c.period.val * crossMat s h a.b b.b c.b := by
  symm
  refine (a.expresses_period.pair b.expresses_period (crossB _ ℂ h)).square c.expresses_period
    (expresses_cross h a b c) ?_ c.formsBasis_dc.linearIndependent
  exact ((Expresses.toMatrix_lift a.d b.d c.d _).mapₛₗ ((X ⊗ Y).period s d)).congr_left
    fun _ => period_crossD ..

namespace MumfordTate

variable {K : IntermediateField ℚ ℂ} {I : Type*}

lemma FrameRule.dR_cross (R : FrameRule K I) :
    ((R.obj a).tens (R.obj b)).dR (R.obj c) (crossMat s h a.b b.b c.b) =
      (crossDMat h a.d b.d c.d).map s :=
  (RSys.dR_eq_iff ..).mpr (Frames.period_cross ..)

omit [Geo.Comparison] in
lemma LandsIn.rationalMat {a b : Type} (hs : LandsIn s K) (A : Matrix a b k) :
    IsRationalPoint K (A.map s) :=
  isRationalPoint_matrix_iff_range.mpr ⟨A.map hs.lift,rfl⟩

theorem EmptyNatural.assemblyStep : EmptyNatural where
  natural K := {
    along ht f h a b := ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩,
      by rw [FrameRule.dR_along]; exact ht.rationalMat _, fun i => i.elim⟩
    shift hs h a b := ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩,
      by rw [FrameRule.dR_shift]; exact hs.rationalMat _, fun i => i.elim⟩
    cross hs h a b c := ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩,
      by rw [FrameRule.dR_cross]; exact hs.rationalMat _, fun i => i.elim⟩ }

end MumfordTate
end OAI.NumberTheory.Transcendence
