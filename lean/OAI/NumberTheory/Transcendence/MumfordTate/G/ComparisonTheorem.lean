module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.LiteralDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.SplitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.RelationDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.HeightDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Groups Deep

local notation "geo" => Geometric comparisonPP

/-- Conclusions at any geometric space. -/
structure ComparisonAt {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) : Prop where
  results : X.ComparisonResults
  native : X.NativeResults
  split :
    ∃ (G : Type) (_ : Group G) (ρ : GK K →* G) (c d : G → Set (Matrix.GeneralLinearGroup n ℂ)),
      X.SplitComponents ρ c d
  relations : X.Relations (tateSys.base bot_le)
  height : X.HeightResults
  goodEtale : X.GoodEtale
  crystalline : ∀ᶠ p in Filter.cofinite, ∀ ι, X.Crystalline p ι
  frobenius : X.FrobeniusClasses pPhi

structure ComparisonTheorem : Prop where
  applicability : ActualSystems comparisonPP
  closed : GeoClosed geo
  tate : geo ⊥ tateSys
  conclusions : AllSys geo (fun _ _ _ _ _ X => ComparisonAt X)
  absolute : AbsolutenessAll geo
  literal : LiteralResults geo

end OAI.NumberTheory.Transcendence.MumfordTate.G
