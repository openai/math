module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame

/-!
# Restriction diagrams supporting flag transfer

In addition to the wild laws and panel, we get local sights
(cabinet: passive bank geometry; chamber: lens with Jensen guarantee,
and plate on this diagram). These live on any slab of positive
horizontal width, at a designated address-free place.

This is an internal strength tailored to the P7 analytic applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Restr

/-- Variant of `WildRestrictionThm`, providing sights. -/
def Target [EN.Env] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (p : ℕ) [Fact p.Prime] (v : r.V), v.val.p.val = p → r.world.addr v = none →
      ∀ (ρ : Gp p → K.G) (σ : P →+* Cp p),
        (∀ x, ‖σ x‖ = v.val.toPlace.abv x) →
        (∀ g x, σ (GField.incl r.le (ρ g x)) = g • σ (GField.incl r.le x)) →
        ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∃ D : Result Ω r c rate, D.Wild ∧ AlwaysSparse D.panel ∧
          ∀ x, 0 < width x → ∃ C : Cabinet Ω p rate,
            Nonempty (Chamber D.panel (D.diagram.loc v) x C.signals ρ C.bank)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
