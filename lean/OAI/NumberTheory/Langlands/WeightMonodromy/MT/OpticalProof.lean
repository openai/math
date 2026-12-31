module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Ice
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Zoom

/-!
# Construction of window optics

Assembly of angular apartment + ordinary rays + stacks + zoom.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN W Thread

set_option backward.isDefEq.respectTransparency.types false in
public theorem opticalProof
    [EmHeatTheorem] [UltraResults] [Bose.FreshAPI] [SensorAPI] [PictureAPI] [RayAPI] [InputAPI]
    (finite : ∀ G : Geo finiteKit, [Control G] → [Split G] → FiniteAPI G)
    (tap : ∀ B : Bank, [B.OK] → TapAPI B) :
    OpticAPI := by
  have : MeltAPI := by
    constructor
    intro _ _ _ _ _ _ x _ _ hab lo hi
    exact Em.heat_fst_split ((x.caps_iff ..).mpr ⟨hab,lo,hi⟩) le_rfl
  have basis (B : Bank) [B.OK] : Basis B := ⟨inferInstance,inferInstance,finite B.geo⟩
  constructor
  intro p _ T G _ _ C r
  have := basis (makeBank C)
  have := tap (makeBank C)
  let H : Hub (makeBank C) p := ⟨Plain.base C,Plain.base_law C r⟩
  have ray : RayLaw C H.baseOptic := {
    plain_ray _ _ hf := Plain.state C r (Plain.fit hf)
    low X _ _ hy _ hf :=
      let ⟨_,i,j⟩ := hf
      (RayAPI.sensor r C).low X hy i j
    sees X _ _ hy _ _ _ hf := Plain.sees C r X hy (Plain.fit hf)
  }
  refine makeOptic_spec C ⟨H.baseOptic, ⟨H.base_laws⟩, ray, shell_law r ray, fun Z => ?_⟩
  have := basis (zoomBank (makeBank C) Z)
  have := tap (zoomBank (makeBank C) Z)
  exact ⟨ice H Z, {
    ok := ⟨ice_laws H Z (Plain.zoom_law C r Z)⟩
    plain _ h _ hf := (series_plain H Z h hf).rep
    stack _ _ _ hf := (series_stack H Z hf).rep
    plain_zero A y h _ q nn _ _ f := Plain.zoom_full C r Z A y h q nn f
  }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
