module

public import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Probing right spectators by columns -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
  {X Y Z a : N}

namespace Column

open CategoryTheory.Langlands

variable (p : Mor (F (tUnit N)) (F a))

def add (X) : Mor (F X) (F (X ⊗ₒ a)) :=
  F.map (tRUnit X).inv ≫ₐ A.wl X p

def prepend (X) : Mor (F X) (F (a ⊗ₒ X)) :=
  F.map (tLUnit X).inv ≫ₐ A.wr p X

lemma add_braid :
    add A p X ≫ₐ F.map (tBraid ..).hom = prepend A p X := by
  have e : (tRUnit X).inv ≫ₐ (tBraid ..).hom = (tLUnit X).inv := by
    apply (tLUnit X).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tBraid_tLUnit,IsoA.inv_hom,IsoA.inv_hom]
  rw [add,Mor.seq_assoc,A.wl_braid,← raₐ% F.map_seq,e]
  rfl

lemma prepend_flip (f : Mor (F X) (F Y)) (h : A.Commute f p) :
    prepend A p X ≫ₐ A.wl a f = f ≫ₐ prepend A p Y := by
  apply (F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  rw [prepend,prepend,Mor.seq_assoc,h.symm.eq,← raₐ% F.map_seq,IsoA.hom_inv,F.map_aid,
    Mor.aid_seq,← raₐ% A.wl_unit,← raₐ% F.map_seq,IsoA.hom_inv,F.map_aid,Mor.aid_seq]

lemma prepend_move :
    prepend A p (Y ⊗ₒ Z) ≫ₐ F.map (tAssoc ..).inv = A.wr (prepend A p Y) Z := by
  apply (F.map_isIso (tAssoc a Y Z).hom_isIso).cancel_right.mp
  have e : (tLUnit Y).inv ▷ₐ Z ≫ₐ (tAssoc ..).hom = (tLUnit (Y ⊗ₒ Z)).inv := by
    apply (tLUnit (Y ⊗ₒ Z)).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tAssoc_tLUnit,← wr_seq,IsoA.inv_hom,tMap_aid,IsoA.inv_hom]
  rw [Mor.seq_assoc,← F.map_seq,IsoA.inv_hom,F.map_aid,Mor.seq_aid,prepend,prepend,
    A.wr_seq,A.wr_passive,Mor.seq_assoc,A.wr_assoc,← raₐ% F.map_seq,e]

variable {G : Type} [AddCommGroup G] {R : Graded N G}

lemma whiskR {g} (f : Car R A g X Y) (h : A.Commute f.arr p) :
    add A p X ≫ₐ (f.whiskR a).arr = f.arr ≫ₐ A.wr (add A p Y) (R.v g) := by
  rw [Car.whiskR,Car.arr_mk,Car.whiskL,Car.arr_mk,Mor.seq_assoc,raₐ% add_braid,
    raₐ% prepend_flip A p _ h,raₐ% prepend_move,← A.wr_passive,← A.wr_seq,
    ← add_braid,Mor.seq_assoc,← F.map_seq,IsoA.hom_inv,F.map_aid,Mor.seq_aid]

abbrev plus (x : Atom N G) (a : N) : Atom N G := ⟨x.g, x.aux ⊗ₒ a⟩

def into (R : Graded N G) (x : Atom N G) : Ent R A x (plus x a) :=
  Ent.ofEq R A rfl (add A p x.aux)

lemma into_seq {x y} (f : Ent R A x y) (h : A.Commute f.arr p) :
    Ent.seq (into A p R x) (show Ent R A (plus x a) (plus y a) from f.whiskR a) =
      Ent.seq f (into A p R y) := by
  rw [Ent.seq,into,Ent.ofEq,Car.regrade_thenTo,Ent.seq,into,Ent.ofEq,Car.thenTo_regrade]
  apply Car.ext
  rw [Car.arr_thenTo,Car.arr_thenTo,Car.arr_pure,Mor.seq_assoc]
  exact (congrArg (_ ≫ₐ ·) (Car.eta_act (f.whiskR a))).trans
    ((whiskR A p f h).trans (congrArg (_ ≫ₐ ·) (Car.act_pure ..).symm))

end Column
end OAI.NumberTheory.Langlands.LatticeModifications
