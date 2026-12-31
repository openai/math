module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Raw receipt-independence interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Supply

class Receipts : Prop where
  vacant {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
    (b : Aboard s p) (w A m) : Mark s w A m → RoleSpare s.U A →
    ∀ r : ∀ i, Slip M i, Auth s A r →
      let f := fun i => (p i).eye.map ((r i).map (A i))
      Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot)
  compare {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
    (b : Aboard s p) (w A m) : Mark s w A m → RoleSpare s.U A →
    ∀ r t : ∀ i, Slip M i, Auth s A r → Auth s A t →
    ∀ P : Plate p, Squeeze s w w P P →
      Ble s p m (fun i => P.signed i (A i) (r i)) (fun i => P.signed i (A i) (t i))

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
