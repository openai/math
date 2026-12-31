module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Kit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
public import OAI.NumberTheory.Langlands.AR.Ladder

/-!
# Packet kit existence target

Intermediate step towards restriction diagrams (prior to assembly).
Includes wild laws already at the kit level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {K P : GField} {Ω : Type}

/-- The packet kit with stationary passive tower. -/
structure Package (r : Request K P) (C : ℝ) (L : Panel.Law Ω) where
  ladder : AR.Ladder (fun v : FinPlace P => v.toPlace.weight) Ω
  good : ladder.Good L
  kit : Kit (ladder.R 0) (fun v : r.V => v.val) r.A K.G
  valid : kit.Valid r.world (ladder.clock 0)
  bounds : kit.Bounded r.world (r.budget C)
  wild (v) : (kit.loc v).Wild r.world v (r.place v).phaseData 1

/-- Existence, with a universal budget constant. -/
def Target : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∃ L : Panel.Law Ω, L.rate = rate ∧ Nonempty (Package r C L)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
