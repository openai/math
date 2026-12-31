module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Bank
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI

/-!
# Operator supply API for splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Shadow Recovery Sample
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level)



namespace Tower.Level

variable {K : Type} [Group K] [TopologicalSpace K]
variable (ρ : K →ₜ* T.K)

/-- Ice is taken at the full level (including completed cuts).
The stage level is L (scalar or full); K ranges over the kernel of projection. -/
structure Storm [MetricSpace B.model.R] (ω : Bank (W := L.wires) B.model L.frame L.score K) : Prop where
  trim : ω.Trim
  rooted : ω.Rooted
  cold {w x} : (Level.full (T := T)).score.rat x →
    x ∈ B.model.onWord w → x ∈ ω.ice w
  turn (g) {x} : (Level.full (T := T)).score.rat x →
    ω.tr g x = (Level.full (T := T)).score.tr (1,ρ g) x
  shared (g : K) (p : (Level.full (T := T)).Pt) :
    ((1,ρ g) : (Level.full (T := T)).Z) • p = p →
    ∀ ⦃x y : Finset B.pool.I⦄, Disjoint x y →
    ∀ ⦃a b⦄, a ∈ ω.ice x → b ∈ ω.ice y →
    IsIdempotentElem a → IsIdempotentElem b → a ≠ 0 → b ≠ 0 →
    ∀ u, (Level.full (T := T)).score.StrictAt p u →
      u * (a*b) = 0 → (1-u) * (ω.tr g a * b) ≠ 0

end Tower.Level


/-- Boundary API for the stage-independent operator climate. -/
def Recovery.HaveStorm : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level)
    {K : Type} [Group K] [TopologicalSpace K]
    (ρ : K →ₜ* T.K), Set.range ρ = (L.kernel : Set T.K) →
  ∃ (_ : MetricSpace B.model.R) (_ : IsTopologicalRing B.model.R)
    (_ : Debit B.model.R) (ω : Bank (W := L.wires) B.model L.frame L.score K), L.Storm ρ ω

end OAI.NumberTheory.Langlands.FundamentalCurve
