module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket

/-!
# Records recovered along tickets

In a scene of ordinary horizontal sections we want the record of a
plaque clearance condition: a morphism into the basic seed which at
sufficiently positive viewers evaluates to the inclusion of the words
meeting this condition. Here we specify such a record simply by saying
it is recovered along some ticket from its namesake at an auxiliary
scene (in the application, a vertical relief morphism in the paid scene).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG CategoryTheory Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
variable (A : Scene L) (m : Seal.Mode) (V : Venue M) (p : Route ι κ)
  (g : A.seed.Rep V.C.Obj)

/-- The morphism `f` in ordinary sections corresponds along a ticket to `b`. -/
def Recover (w : A.seed.Obj)
    {Y : V.C.Obj} (b : Y ⟶ g.obj w)
    {X : (A.sec m).C.Obj} (f : X ⟶ (A.gen m).obj w) : Prop :=
  ∃ F, A.Ticket m V p g 1 F ∧
    ∃ (i : (A.gen m).post F.h ≅ g.post (V.delay L p).h)
      (e : F.h.obj X ≅ (V.delay L p).h.obj Y),
      F.h.map f ≫ i.hom.app w = e.hom ≫ (V.delay L p).h.map b

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
