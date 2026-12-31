module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.FundamentalCurve.Orbits
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure

/-!
# Ground geometry from orbit and contact laws
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Level

variable [HaveLevelContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

theorem Level.lambdaRules (L : T.Level) : L.ground.LambdaRules :=
  Ground.lambda_of_good _ CompactPt.good_contact (fun z x => CompactPt.contact_smul x z)

theorem geometry [HavePrimeDistribution] [ContactMarginal T.K] :
    (full (T := T)).ground.Geometry := by
  have := haveCylRules
  have := (full (T := T)).lambdaRules
  have := Ground.vague_of_open (full (T := T)).ground CompactPt.isOpenMap_orbit
  have : (full (T := T)).ground.Marginal := by
    apply Ground.marginal_of_pos
    intro x
    have h := ContactMarginal.positive (K := T.K) x
    rw [PlacePt.rational_eq_label] at h
    exact h
  exact gameGeometry T

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
