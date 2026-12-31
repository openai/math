module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Hinge.Low

/-! Peak stage certificate. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Fort
open Shape

variable {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}

structure Vault (F : A.Fort f) (L : A.D.Trace → F.bunker.Ledger) : Prop where
  paid {ν} : A.D.Balanced ν → (L ν).Paid
  follows (i) : Farm.Follows A.D fun ν => (L ν).crop i
  gross {ν} (hν : A.D.Balanced ν) (i)
    {Leg : Type} [Fintype Leg] (c : ClockData Leg) (e : c.Panel ≃ S.Panel)
    (hd : ∀ j, c.dim j = S.panelDim (e j)) (w) {j : ℝ} (hj : 0 ≤ j) :
    ((L ν).crop i).gross ((F.X i).farm.hrz w + j • (F.X i).P.xi) =
      ν 1 * c.contact (f.speed ∘ e) (S.signed w ∘ e) j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Fort
