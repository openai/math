module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Ledger crews outstanding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir

open Ordnance

def Alights (r : Reservoir) : Prop :=
  ∀ {R : Roster} {S : Shape R} {A : Ordnance S} {ν} {e : A.Epoch},
    r.accept ν e →
    ∀ {F : FieldOver R.toGround} {C : Scene S F} {t} (h : A.Active C t) (X : A.Rig),
    Keeper h (e.cal h X) (e.ledger.crop X) (A.D.weight ν)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
