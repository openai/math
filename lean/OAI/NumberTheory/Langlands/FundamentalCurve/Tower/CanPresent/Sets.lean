module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture

/-!
# The standard span can be formed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]

/-- The standard span construction is available. -/
structure CanPresent (b : Option T.Level) where
  [compact : ∀ L : T.Level, L.CompactLaws]
  [scores : ∀ L : T.Level, L.CoreScores]
  [aperture : T.ApertureRules]
  mode : aperture.mode = b
  [size : T.Sized]
  [fabric : T.Fabric]
  [table : T.high.Table]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
