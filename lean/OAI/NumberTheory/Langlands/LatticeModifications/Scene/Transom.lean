module

public import OAI.NumberTheory.Langlands.LatticeModifications.Torsion.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.LatticeModifications.Torsion.Slit.OnPlate
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Split
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.BUP.Send

/-!
# Collapse on an auxiliary slit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab _root_.OAI.NumberTheory.Langlands.LatticeModifications.Torsion

namespace Scene

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {V : Venue M} {p : Route ι κ}
    {g : A.seed.Rep V.C.Obj} {r : ℝ} {x : A.seed.Obj} {a b : A.seed.edge x x}

private lemma compare {C : TriCat.{0}} {X : C} {f g : X ⟶ X} (s t : Slit C f g)
    {q : Cuts C} {a} (h : q.Ioc a (a+1) X) :
    Nonempty (s.T ≅ t.T) ∧ Nonempty (s.S ≅ t.S) :=
  ⟨⟨(Stern.period_same q s.tri s.other_tri t.tri t.other_tri h h
      (s.factor.trans t.factor.symm)).choose⟩,
   ⟨(Stern.period_same q s.other_tri s.tri t.other_tri t.tri h h
      (s.reverse.trans t.reverse.symm)).choose⟩⟩

private lemma constShip {X : (V.defer L p).C.Obj} {Y : V.C.Obj}
    (i : X ≅ (V.delay L p).h.obj Y) :
    VenueHelp.Ships V L p (fun _ => Y) X := by
  obtain ⟨u,v,h⟩ := (V.P.price M.base).bounded Y
  let z : (V.deferCat L p).bup.pre.Obj :=
    ⟨fun _ => Y, ⟨u,v,.of_forall fun _ => h⟩, _, .of_forall fun _ => le_refl
      ((V.deferCat L p).bid L.base 0 Y).m⟩
  exact ⟨z,rfl,⟨(i ≪≫ ((V.exec_delay L p).obj Y z
    (fun _ => ⟨DMap.objId _ _⟩)).some).symm⟩⟩

theorem Ticket.slit {F} (e : A.Ticket m V p g r F) (tiny : A.Tiny m)
    (s : Slit (A.sec m).C.triCat ((A.gen m).map a) ((A.gen m).map b))
    (t : Slit V.C.triCat (g.map a) (g.map b)) :
    VenueHelp.Ships V L p (fun _ => t.T) (F.h.obj s.T) ∧
    VenueHelp.Ships V L p (fun _ => t.S) (F.h.obj s.S) := by
  obtain ⟨i⟩ := e.gen
  let u := s.post F.exact
  let v : Slit _ (F.h.map ((A.gen m).map a)) (F.h.map ((A.gen m).map b)) :=
    (t.post (V.delay L p).exact).dress (Graph.Rep.isoAt i x)
      (i.hom.naturality a) (i.hom.naturality b)
  obtain ⟨z,hz,h⟩ := tiny Unit (fun _ => x) (show (0:ℝ)<1/2 by norm_num)
  have k : ((V.defer L p).P.price z).Ioc (-(1/2)) (-(1/2)+1) (F.h.obj ((A.gen m).obj x)) := by
    rw [show (-(1/2:ℝ)+1) = 1/2 by norm_num]
    exact ⟨(e.shows hz).high (h ()).1, (e.shows hz).low (h ()).2⟩
  obtain ⟨⟨i⟩,⟨j⟩⟩ := compare u v k
  exact ⟨constShip i,constShip j⟩

theorem Passbook.Booth.pull_slit {d : Direction L} {Q : A.Passbook d} {n}
    (h : Q.Booth m n) (tiny : A.Tiny m)
    (s : Slit (A.sec m).C.triCat ((A.gen m).map a) ((A.gen m).map b))
    (t : Slit Q.till.home.C.triCat (Q.seed.map a) (Q.seed.map b)) :
    Q.Pull m s.T (fun _ => t.T) ∧ Q.Pull m s.S (fun _ => t.S) := by
  obtain ⟨_,e⟩ := h.soldAt
  obtain ⟨p,q⟩ := e.slit tiny s t
  exact ⟨⟨_,e,p⟩,_,e,q⟩

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
