module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official
public import OAI.NumberTheory.Langlands.Transverse.FlagAPI

/-!
# Fabrication theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

namespace Foundry

class FabricAPI : Prop where
  make {F : Type} [Field F] [NumberField F] (B : Backdrop) (S : FieldSetup F)
    (r : B.N → ℝ) :
    Spigot.IsRank (fun X : B.N.op => r X.unop) →
    r (tUnit B.N) = 1 →
    Spigot.Supply (fun X : B.N.op => r X.unop) →
    (∀ w, (B.lib S).Strong w) →
    Transverse.FlagKit r →
    Transverse.FlagKit (fun X : B.N.op => r X.unop) →
    ∃ (g : Foundry B S) (s : g.Shop),
      g.rank = (fun X => r X.unop) ∧ g.Ready ∧ s.Official

end Foundry
end OAI.NumberTheory.Langlands.LatticeModifications
