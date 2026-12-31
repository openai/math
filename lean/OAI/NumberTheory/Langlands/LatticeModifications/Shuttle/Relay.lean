module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.LoopRide
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Tram
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Canopy

/-!
# Pushing a priced arrow through a corner and paid screen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open CategoryTheory.Functor

lemma canopyChain {C D : TriCat.{0}} {q : C ⥤ D} {neg : C → Prop} (h : Fractions neg q)
    (t : TriCat.Exact q) {Y : ℕ ⥤ C} {A L : ℕ ⥤ D} (f : A ⟶ L) (e : L ≅ Y ⋙ q) :
    ∃ (Z : ℕ ⥤ C) (g : Z ⟶ Y), Echo f (whiskerRight g q) := by
  obtain ⟨Z,b,d,i,w,k,s⟩ := canopy h t Y.obj (fun n => Y.map (stride n)) A.obj
    (fun n => A.map (stride n)) (f ≫ e.hom).app (fun n => (f ≫ e.hom).naturality _)
  refine ⟨Functor.ofSequence b, NatTrans.ofSequence d
    (fun n => by rw [ofSequence_map_homOfLE_succ]; exact w n),
    Echo.components i (fun n => e.app n) ?_ (fun n => e.hom.naturality _) (fun n => (s n).symm)⟩
  intro n
  rw [Functor.comp_map]
  rw [show stride n = homOfLE (Nat.le_succ n) from rfl,ofSequence_map_homOfLE_succ]
  exact k n

open DGCat Stem

variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable {b c : Bay U} {K L : Shape}

variable (r : b.Ride c K)
variable {A N : ℕ ⥤ (L ⤇ b.sea).Obj} (f : A ⟶ N) (i : L.Obj)
variable {Y : ℕ ⥤ b.germ.Obj}

abbrev cabin (c : Bay U) (K : Shape) (i : L.Obj) :=
  ((c.arch.comp (vert c.sea i).enh).post K).h

private lemma link :
    Nonempty (loopRide r.low L ⋙ cabin c K i ≅
      ((vert b.sea i).h ⋙ b.arch.h) ⋙ r.high.h) := by
  rw [cabin,loop_bill,Functor.assoc,Functor.assoc]
  exact ⟨isoWhiskerLeft _ (Bay.square_h r.rise).some⟩

lemma relay
    (e : N ⋙ (vert b.sea i).h ⋙ b.arch.h ≅ Y ⋙ b.sail.h) :
    ∃ (H : ℕ ⥤ b.germ.Obj) (u : H ⟶ Y),
      Echo (whiskerRight u r.glass)
        (whiskerRight (whiskerRight f (loopRide r.low L)) (cabin c K i)) ∧
      ∀ n, b.Tickets (H.obj n) ((A.obj n).ob i) := by
  obtain ⟨H,u,v⟩ := canopyChain b.verdier.toFractions b.sail.exact
    (whiskerRight f ((vert b.sea i).h ⋙ b.arch.h)) e
  refine ⟨H,u,?_,?_⟩
  · apply Echo.symm
    exact (Echo.two (link r i).some _).trans <|
      (Echo.regroup ..).symm.trans <|
      (v.whisker _).trans (Echo.two (Bay.square_h r.lift).some.symm _)
  · obtain ⟨a,_,_⟩ := v
    exact fun n => ⟨a.symm.app n⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
