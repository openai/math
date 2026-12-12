module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-! # Frames on the unit -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] (s : k →+* ℂ)

namespace Cell

lemma castB_unitB {S : Scheme.{0}} (t : S.pt ℂ) (R A : Type)
    [CommRing R] [CommRing A] [Algebra R A] (x) :
    (single (SFT.base S)).castB t 0 R A (unitB t R x) =
      unitB t A (algebraMap R A x) := by
  apply (singleB t A 0 (SFT.base S)).injective
  rw [singleB_unitB, castB_apply]
  erw [singleS_postS, singleB_unitB, Betti.post_constClass]
  rfl

variable [Geo.Comparison]

/-- Canonical frames on the unit. -/
def unitFrames : (𝟙_ (Cell (SchFT k))).Frames s 0 Unit where
  b := unitBBasis s
  d := (Basis.singleton Unit k).map (.ofBijective _ (bijective_unitD s))

lemma unitFrames_b : (unitFrames s).b = unitBBasis s := rfl

lemma unitFrames_b_apply (i) : (unitFrames s).b i = unitB (Sp.pt s) ℚ 1 :=
  unitBBasis_apply ..

lemma unitFrames_d_apply (i) : (unitFrames s).d i = unitD k 1 := by
  rw [unitFrames, Basis.map_apply, Basis.singleton_apply]
  rfl

lemma unitFrames_period : (unitFrames s).period = 1 := by
  rw [Frames.period]
  have e : (unitFrames s).bc = (unitFrames s).dc := by
    funext i
    rw [Frames.bc, Frames.dc, unitFrames_b_apply, unitFrames_d_apply]
    erw [castB_unitB, period_unitD, map_one, map_one s]
  rw [← e]
  exact (unitFrames s).formsBasis_bc.glBetween_self

end Cell

namespace MumfordTate.FrameRule.Natural
open Cell Groups

variable {s} [Geo.Comparison] {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I}

lemma obj_unit (hR : R.Natural) (hs : LandsIn s K) :
    R.obj (unitFrames s) = RSys.unit K I := by
  refine RSys.ext (unitFrames_period s) (funext fun i => ?_)
  rw [← (hR.reads hs (unitFrames s)).inl, gsys_unit]
  rfl

end MumfordTate.FrameRule.Natural
end OAI.NumberTheory.Transcendence
