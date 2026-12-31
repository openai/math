module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Theorem
public import OAI.NumberTheory.Langlands.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

/-- Existence of enriched restriction diagrams. -/
def Enrichment : Prop :=
  ∀ pstar : Nat.Primes, 29 ≤ pstar.val →
  ∃ c : ℝ, 8 ≤ c ∧
    ∀ K : GField, Unram K pstar →
    ∀ track addr : Finset Nat.Primes, (∀ p ∈ track, Unram K p) →
    ∀ (Y : Type) [Finite Y] [Nonempty Y] [MulAction K.G Y],
      (∀ a b : Y, ∃ g : K.G, g • a = b) →
    ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
      ∃ (C D : Ac.{0}) (_ : Abel C) (_ : Measured C) (_ : Abel D) (_ : Measured D)
        (B : Diagram C (places K track) (Option addr) K.G) (P : Panel Ω C D)
        (F : Layer B Y) (W : World (places K track) (Option addr) K.G),
        F.Law W (sites K track addr Y) (NumberField.rootDiscr K) c ∧ P.rate = rate

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
