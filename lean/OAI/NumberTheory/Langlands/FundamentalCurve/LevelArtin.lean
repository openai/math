module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.GField.Restrict

/-! The scalar and Artin levels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

instance : IsCompactLie Unit := IsLie.isCompactLie _

instance {F : Type} [Field F] [NumberField F] : IsCompactLie Gal(F/ℚ) :=
  IsLie.isCompactLie _

class ScalarLevelAPI : Prop where
  level (B : Base) [B.Valid] : B.P.scalarMotion.IsLevel

class ArtinLevelAPI : Prop where
  level (B : Base) [B.Valid] (F : GField) : (B.artin F).IsLevel
  retained_cofinite (B : Base) (F : GField) :
    (B.artin F).retained ∈ Filter.cofinite
  res (B : Base) [B.Valid] {F E : GField} (h : F ≤ E) {p} (hp : p ∈ (B.artin F).retained)
    (e : B.P.Eval p) :
    GField.res h ((B.artin E).h p e) = (B.artin F).h p e

theorem ArtinLevelAPI.transition [ArtinLevelAPI] (B : Base) [B.Valid] {F E : GField} (h : F ≤ E) :
    (B.artin E).Transition (B.artin F)
      (TimeGroup.map ⟨GField.res h, continuous_of_discreteTopology⟩) := by
  refine ⟨TimeGroup.TimePreserving.map _, ?_⟩
  filter_upwards [(ArtinLevelAPI.level B F).retained_mem] with p hp e
  exact Prod.ext rfl (ArtinLevelAPI.res B h hp e)

end OAI.NumberTheory.Langlands.FundamentalCurve
