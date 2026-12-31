module

public import OAI.NumberTheory.Langlands.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic

/-!
# Performance upstairs through a detector

Halo criterion ⇒ a compatible performance, compatible also with
specified proxy data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Lab
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  {q : Prices ι D} {r : ℝ} {i : (A.sec m).C ⟶ D}
  (t : Concert D B)
  (w : Halo (A.gen m) (acFunctor i.rep.h) t.data)

/-- A performance upstairs, compatible with the detector and the proxy lifts. -/
structure Spotlight where
  play : Performance (A.sec m).C B
  inner (a) : A.Inner m (play.actor a)
  pair : play.data.Bridge t.data (acFunctor i.rep.h)
  near (x) (a) :
    (acFunctor i.rep.h).Near ((pair.square a).cmp.app ((A.gen m).seat x)) (w.via x a)

namespace Acoustic

variable [SealLaw] {t w}
  (s : A.Acoustic m)
  (c : L.Clear m q)
  (hi : A.Runs m q r i)
  (access : ∀ a, L.Access q q (t.actor a))
  (g : w.Good)

section
include s c hi

variable
  {d : AF (A.sec m).C.triCat.ac D.triCat.ac} (F : OverAF d) (h : A.Entry m q F.enh)
  {y : A.seed.Obj → (A.sec m).C.triCat.ac}
  (v : ∀ x, IsoA (d ((A.gen m).seat x)) (acFunctor i.rep.h (y x)))

include h

private lemma pick (edge : ∀ {a b} (e : A.seed.edge a b),
    (acFunctor i.rep.h).Thread (v a) (v b) (d.map ((A.gen m).speak e))) :
    ∃ (G : Enh (A.sec m).C (A.sec m).C) (_ : A.Inner m G),
      ∃ u : ∀ x, IsoA (y x) (acFunctor G.h ((A.gen m).seat x)),
        ∀ {a b} (e : A.seed.edge a b),
        d.map ((A.gen m).speak e) ≫ₐ (v b).hom ≫ₐ (acFunctor i.rep.h).map (u b).hom =
          (v a).hom ≫ₐ (acFunctor i.rep.h).map ((u a).hom ≫ₐ
            (acFunctor G.h).map ((A.gen m).speak e)) := by
  choose l el using @edge
  let g : A.seed.Rep (A.sec m).C.Obj := ⟨y,l⟩
  obtain ⟨G,hG,⟨z⟩⟩ := s.ready.inner c hi h (g := g)
    (Graph.Rep.isoMk (fun x =>
      ⟨(v x).hom,(v x).inv,(v x).hom_inv,(v x).inv_hom⟩) (fun e => by
        have k := el e
        rw [← F.map_eq] at k
        exact k))
  let u : ∀ x, IsoA (y x) (acFunctor G.h ((A.gen m).seat x)) :=
    fun x => acIso (Graph.Rep.isoAt z.symm x)
  refine ⟨G,hG,u,?_⟩
  intro a b e
  rw [← Mor.seq_assoc,el,Mor.seq_assoc,← AF.map_seq]
  have t : l e ≫ₐ (u b).hom = (u a).hom ≫ₐ (acFunctor G.h).map ((A.gen m).speak e) :=
    z.inv.naturality e
  rw [t]

private lemma lift (edge : ∀ {a b} (e : A.seed.edge a b),
    (acFunctor i.rep.h).Thread (v a) (v b) (d.map ((A.gen m).speak e))) :
    ∃ (u : AF (A.sec m).C.triCat.ac (A.sec m).C.triCat.ac)
      (G : OverAF u) (_ : A.Inner m G.enh)
      (j : AI d (u.seq (acFunctor i.rep.h))),
      F.promoted (G.seq (OverAF.basic i.rep)) j.hom ∧
      ∀ x, (acFunctor i.rep.h).Near (j.app ((A.gen m).seat x)) (v x) := by
  obtain ⟨G,hG,k,n⟩ := s.pick c hi F h v edge
  let R := OverAF.basic G
  have mR : A.Inner m R.enh := hG
  obtain ⟨j,p,e⟩ := (s.audible c).lift_iso h ((s.booth c hi).see' mR)
    (fun x => (v x).trans ((acFunctor i.rep.h).iso (k x))) (fun f => by
      have a := n f
      rw [AF.map_seq,← Mor.seq_assoc (v _).hom] at a
      exact a)
  refine ⟨_,R,mR,j,p,fun x => AF.Near.symm ⟨k x,(e x).symm⟩⟩

end

include s c hi access g

private lemma liftActor (a : B) :
    ∃ (u : AF (A.sec m).C.triCat.ac (A.sec m).C.triCat.ac) (F : OverAF u)
      (j : Join (OverAF.basic i.rep) (OverAF.basic i.rep) F (t.perform.obj a)),
      A.Inner m F.enh ∧
      ∀ x, (acFunctor i.rep.h).Near (j.link.cmp.app ((A.gen m).seat x)) (w.via x a) := by
  let F := (OverAF.basic i.rep).seq (t.perform.obj a)
  have h : A.Entry m q F.enh := (Access.shows hi).comp (access a)
  obtain ⟨_,G,k,d,p,e⟩ := s.lift c hi F h (fun x => w.via x a) (fun b => by
    have l := g.edge b a
    exact l)
  exact ⟨_,G,⟨⟨d⟩,p⟩,k,e⟩

lemma spotlight (laws : ∀ x, t.data.Laws (acFunctor i.rep.h ((A.gen m).seat x))) : Nonempty (Spotlight t w) := by
  choose f F j k e using s.liftActor c hi access g
  let b : Booth.Cast t (OverAF.basic i.rep) := ⟨f,F,j⟩
  have p : b.Plays w := fun x a => e a x
  have work := Booth.Cast.works p g k
  have h := s.booth c hi
  exact ⟨⟨h.showtime work laws,k,h.link work,p⟩⟩

end Acoustic

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
