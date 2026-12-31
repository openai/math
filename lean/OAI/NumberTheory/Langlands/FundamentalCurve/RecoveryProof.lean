module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRecovery
public import OAI.NumberTheory.Langlands.Pitch
public import OAI.NumberTheory.Langlands.SeedAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! # Recognizing motions on covers -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet Filter

theorem coverRecovery_of_apis
    [SingleLevelActionAPI] [HaveTiltTrick] [Jet.SetupAPI] [Jet.MotionAPI]
    [VisibilityAPI] [TangentAPI] : CoverRecoveryAPI where
  recovery := by
    intro B _ _ G _ _ _ _ _ D h
    obtain ⟨Q, hQ⟩ := VisibilityAPI.seed B _ h
    filter_upwards [hQ.thin] with p hp m hm hle hr e g
    have := hm.valid.places.spec hr
    have stab := (hm.tanStab_displacement hr e).project
      (f := .id _) ((WireSys.SubRightAct.comp_id _).le.trans hle)
    exact ⟨fun hx => hp.unique _ (hQ.stab hx) (hQ.stab stab), by rintro rfl; exact stab⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
