module

public import OAI.NumberTheory.Langlands.ToProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LieTheory.Langlands

open Filter

class HaveCylRules : Prop where
  rules (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : Pattern.CylRules K
  pull {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    {a : Pattern (TimeGroup K)} (π : H →ₜ* K) :
    Function.Surjective π → a.IsProfile → (a.pull π).IsProfile
  desc {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] {a : Pattern (TimeGroup K)} :
    a.IsProfile → ∀ᶠ q : LieQuotient K in atTop,
      ∃ b : Pattern (TimeGroup q.G), b.IsProfile ∧ Smooth b.height ∧ a = b.pull q.proj

attribute [instance] HaveCylRules.rules

end OAI.NumberTheory.Langlands.FundamentalCurve
