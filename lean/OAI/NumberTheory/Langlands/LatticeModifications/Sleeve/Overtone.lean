module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview

/-!
# The shared Baton squeeze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

set_option autoImplicit false

open PIT Supply Filter Cuisine
open scoped Topology

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
  {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Hypotheses to prove preview for a plan p by velocity squeeze:
comparing with plans at nearby speeds over a *fixed* era.
At the level of recipe fees and spread fees we have convergence,
while on wide tests we have kernel inclusion. And we have the supply
to test songs through one Baton sequence across that comparison. -/
structure Overtone (p : Plan s v Z) (J : UFrame ℕ) {κ : Type} (l : Filter κ)
    (q : κ → Plan s v Z) (wide : Qty → Prop)
    (fee : Qty → Z → ℝ) (fee' : κ → Qty → Z → ℝ) : Prop where
  wage {a x u} : p.lease a x u → wide x
  rise {b w r} : (p.side b).turn w r → 0 ≤ w
  good : ∀ i, (p.recipe i).Good s wide fee
  casts : ∀ᶠ k in l,
    (q k).side = p.side ∧ (q k).epic = p.epic ∧ (q k).lease = p.lease ∧
    (∀ i, ((q k).recipe i).Good s wide (fee' k)) ∧ Preview (q k) J
  climb : ∀ᶠ k in l, ∀ i, ∀ {x a y m c}, wide x → Swell M s x a y m c →
    ∀ z, (p.recipe i).k x a z ≤ ((q k).recipe i).k x a z
  wageCont (x z) : wide x → Tendsto (fee' · x z) l (𝓝 (fee x z))
  joy (a x u z) : Tendsto (fun k => (q k).xi a x u z) l (𝓝 (p.xi a x u z))
  color {a x u u' z} : p.cross a x u u' z → ∀ᶠ k in l, (q k).cross a x u u' z
  plus {a x u u' z δ} : p.allow a x u u' z δ → ∀ ε > 0,
    ∀ᶠ k in l, ∃ δ' ≤ δ + ε, (q k).allow a x u u' z δ'
  sings {b w r} : (p.side b).turn w r →
    ∃ f, (p.side b).Offers J w r f ∧ ∀ᶠ k in l, (q k).Courts J b w r f

class TuneLaw : Prop where
  transfer {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} [s.U.CI] {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {p : Plan s v Z} {J : UFrame ℕ} {κ : Type} {l : Filter κ} [l.NeBot]
    {q wide fee fee'} (o : Overtone p J l q wide fee fee') : Preview p J

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
