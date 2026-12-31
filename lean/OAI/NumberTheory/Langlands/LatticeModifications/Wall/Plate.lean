module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep

/-!
# Fixed-plate transport (Captain)

When moving tags the framed variant of `Scene.rep` preserves
the Pilot *on the nose*, not just up to changing actors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}

namespace Scene
open Shape

lemma Framed.exists_rep_pilot (C') (x : C.Framed) :
    ∃ y : Scene.Framed C', x.pilot = y.pilot ∧
      ∀ s, C.TagsNear C' s → CrossNear (.const s) x.strings y.strings := by
  obtain ⟨y,e,c,h⟩ := exists_rep_framed C' x
  refine ⟨y, ?_, h⟩
  have d : x.pilot.data = y.pilot.data := by
    apply S.full_bijective.1
    rw [pilot_full, pilot_full]
    exact funext e
  refine Pilot.ext d (Badge.ext ?_ (funext fun i => ?_))
  · rw [← Pilot.red, ← Pilot.red, d]
  · obtain ⟨s,hs,n⟩ := C.exists_tagsNear C'
    rw [pilot_g, pilot_g]
    refine Gauge.congr_bot.mp ((c i s hs n).map _ fun z hz => ?_)
    change F.residueFrame z = 0
    rw [FieldOver.residueFrame, RingHom.comp_apply, red_eq_zero_depth hs hz, map_zero]

end Scene

open AG Scene
namespace Model.Calibrated
variable {O : Layer S} {T : Trait S} {D : Setting R}
  {M : Model O T} {r : Reading D O} {t : unitBall F.K}

/-- Across scenes with tags matching through a fixed depth.
If a sticker is constant on balls of this radius at the *limit* scene,
the sticker of each pre-limit frame (read using its Pilot)
is **equal**, not just close, to that of its representative at the limit.

No calibration or other good property of the varying tags is required. -/
lemma plate (cal : M.Calibrated r t C) (e : VDivR M.farm.param) {s : ℝ}
    (ht : C.TagsNear C' s) (d : D.Stone)
    (x : C.Strings) (lc : ∀ z ∈ C.ball x s, M.read r t z d e = M.read r t x d e)
    (y : C'.Framed) (h : CrossNear (.const s) x y.strings) :
    M.measure r t y.pilot d e = M.read r t x d e := by
  obtain ⟨z,same,cross⟩ := y.exists_rep_pilot C
  rw [same, cal.reads _ _ z rfl]
  exact lc _ (h.trans (cross s ht.symm)).near

end Model.Calibrated
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
