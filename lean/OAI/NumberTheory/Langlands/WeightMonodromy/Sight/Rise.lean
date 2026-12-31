module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Dais
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI

/-!
# Rise: output of enhanced interpolation, lift and ticket machine

For each request and choice of depot with prescribed embedding
and active inertia map, we have entropy interpolation and prices,
a Gaussian lift and a dais for the active projection at the depot.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN Thick Restr Restr.Packet Arrows

variable [Env] [LiftGeo.SolidAPI]

class Rise : Prop where
  build :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
      {K P : GField} (r : Request K P), r.Valid →
        ∀ (v : FinPlace P) (ρ : Gp v.p → K.G) (σ : P →+* Cp v.p),
          (∀ x, ‖σ x‖ = v.toPlace.abv x) →
          (∀ g x, σ (GField.incl r.le (ρ g x)) = g • σ (GField.incl r.le x)) →
          ∀ δ, 0 < δ →
          ∃ (L : Loom (weights P)) (A : Layer r L)
            (p : LiftPack L.world (weights P))
            (b : Jets.Projection (L.world.loc v) K r.anchor)
            (d : Dais p.S δ v v.p),
            A.press.Law ∧ A.press.Price c ∧ A.Kites v b ∧ d.Ready p.L b ρ

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
