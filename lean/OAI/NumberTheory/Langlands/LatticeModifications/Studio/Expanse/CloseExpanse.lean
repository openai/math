module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Expanse claims -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

attribute [local instance] haveCanvasLaw haveCastLaw

variable {ι : Type} {U : Studio ι} {Y : Mint U.heart} {L : Lab ι} {b : ℕ} {r : ℝ}

/-- At any valid station, any expanse receives relative entries.
Its display-evaluation is faithful on generators and tells you
the action of all chosen edges; the entry displays even relative
to given generator identifications. See `Earned`. -/
theorem expanded (S : U.Expanse Y) (m : Seal.Mode)
    (v : U.Valid L b) (y : Y.Good r) :
    S.Earned m L b r := by
  exact S.earned m v y


theorem of_production {I D : Type} [AddCommGroup D] {M : PIT.Machine I}
    {B : PIT.Playbill M D ι} (h : B.Production L b)
    {Y : Mint B.reader.heart} (y : Y.Good r)
    (S : B.studio.Expanse Y) (m : Seal.Mode) :
    S.Earned m L b r := by
  exact S.expanded m h.valid y

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse
