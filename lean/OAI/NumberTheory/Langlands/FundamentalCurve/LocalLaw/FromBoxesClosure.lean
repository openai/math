module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FromBoxes
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.CanonClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

public theorem fromBoxes : FromBoxes := by
  constructor
  · intro D _ _ _ _ F h inv _ g
    obtain ⟨E, k⟩ := Build.fromCanon
      ⟨F, g, inv, h.central, fun _ => h.range_time, fun _ => h.volume⟩
    exact ⟨E, k.ordinary, k.branched h.period_pos, k.adaptive⟩
  · intro D _ _ _ _ F h inv _ g
    obtain ⟨c, -, -, a, b⟩ := h.central
    have : ¬ 0 < period D := by simp [h.period_eq]
    obtain ⟨E, k⟩ := Build.fromCanon
      ⟨F, g, inv, ⟨c 1,b _, by simp [a]⟩, fun p => (this p).elim, fun p => (this p).elim⟩
    exact ⟨E, k.ordinary, k.contact, k.adaptive⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
