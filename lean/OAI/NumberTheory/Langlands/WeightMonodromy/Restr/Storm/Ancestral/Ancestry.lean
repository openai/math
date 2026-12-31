module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Theorem

/-!
# Ancestral reels

This asks slightly more than `Packet.ReelTheorem`:
retain `Layer.Agrees` and `Stock.WithJets` witnesses and `Trail`s.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Thick Packet
open EN Arrows

def Ancestral : Prop :=
  ∃ (_ : EmAtlasTheorem) (_ : AtlasTheorem) (_ : Win.RoomAPI),
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {K P : GField} (r : Request K P), r.Valid →
        ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
          ∃ (S : Stock P) (L : Loom (weights P)) (m : S.Limit L) (ds : S.JetSeq)
            (layer : Layer r L)
            (D : ℕ → ℝ) (A : ∀ i, Source layer.press Ω (D i)) (l : Panel.Law Ω),
            let g : Reel r Ω := ⟨ℕ, UFrame.omega, layer.press, D, A⟩
            S.WithJets ds ∧ layer.Agrees m ds ∧ l.rate = rate ∧ g.Ready l c ∧
            ∀ i, ∃ f, Nonempty (Dawn.Trail f l (A i).toCartridge)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
