module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Yearbook.Bid
import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Yearbook.Parlay
import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Payout
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Charge closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Filter Supply PIT Bursary
open scoped Ac _root_.Topology

namespace Yearbook
open Pad

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop} {I : Type}

attribute [local instance] openWater

variable (y : Yearbook s I)

private lemma fair : y.Law := fun _ => Tailor.paymentLaw _ _ _ _

theorem holing : y.Holes := by
  exact (fair y).holes

theorem available : y.Available := by
  exact (fair y).available

end Yearbook
end OAI.NumberTheory.Langlands.LatticeModifications.Bid
