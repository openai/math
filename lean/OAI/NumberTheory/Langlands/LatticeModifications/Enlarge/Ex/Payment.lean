module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {G : Graph}

abbrev wage (P : Venue M) (B : Venue.Writer κ) (x : P.C.Obj) := B (P.P.χ x)

/--
A charge on D paid via P, prescribing writer B.
Use a ticket preserving generator assignments on G.
The venue D need not itself have a specified presentation.
No validity (e.g., pricing laws) is included.
-/
structure Payment (p : Route ι κ) (D : Venue L) (P : Venue M)
    (x : G.Rep D.C.Obj) (y : G.Rep P.C.Obj)
    (B : Venue.Writer κ) (k : ℝ) (q : D.C.Obj → ℂ) : Prop where
  charge : IsCharge (C := P.C.triCat) (wage P B)
  bound : P.Funds (p L.base) k (wage P B)
  ticket : ∃ (r : ℝ) (t : D.C ⟶ (P.defer L p).C), BP.Shows t r ∧
    Nonempty (x.post t.h ≅ y.post (P.delay L p).h) ∧
    t.collect r (P.late L p (wage P B)) = q

/-- A unit-rate mailing preserving generator assignments. -/
structure Retains {D : Venue L} (m : Mail D) (x : G.Rep D.C.Obj)
    (x' : G.Rep m.room.C.Obj) : Prop where
  shows : BP.Shows m.send 1
  image : Nonempty (x.post m.send.h ≅ x')

/-- Receipt of the paid assignments by enhanced map (also at non-unit rate). -/
def Receives (P P' : Venue M) (y : G.Rep P.C.Obj) (y' : G.Rep P'.C.Obj) : Prop :=
  ∃ (s : ℝ) (j : P.C ⟶ P'.C), BP.Shows j s ∧ Nonempty (y.post j.h ≅ y')

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
