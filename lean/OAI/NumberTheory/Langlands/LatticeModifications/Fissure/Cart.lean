module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-! # Assay with receipts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p : Lamps M} (s : PIT.Station I) (w : Qty) (slots : Finset ℕ)

/-- Signed comparison. -/
def Single (P Q : Plate p) :=
  ∀ A B m, Intent s w slots A B m →
    ∀ r t, Auth (M := M) s (crowd A B) r → Auth (M := M) s A t →
      Beq s p m (fun i => P.signed i (crowd A B i) (r i))
        (fun i => market p i (A i) (B i) (Q.signed i (A i) (t i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
