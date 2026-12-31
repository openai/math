module
public import OAI.NumberTheory.Langlands.DG.Audible
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Taking a tune off the spool

Two spectator actions applied to generators. To lift the tune from
a family of proxies to all spectators, we might not have enough
ambient arrows *between* spectators. We instead use links between
the resulting arrows at vertices on both sides. Links need not be
natural in the generator. They include all honest spectator arrows.
Enough links to proxies can be chosen natural at least at any one
edge. The tune comparison at proxies should be natural with respect
to links.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open DG
open scoped Ac

variable {A : Ac.{0}} [Tensor A]
  {C D : DGCat.{0}} [Stable C] [Stable D] {G : Graph}
  (X : G.Rep C.Obj) (Y : G.Rep D.Obj)
  (e : ActionA C.triCat.ac A) (d : ActionA D.triCat.ac A)
  {T : Type} (p : T → A)

structure Wheel where
  link (x) {a b} :
    Mor (e (X.seat x) a) (e (X.seat x) b) → Mor (d (Y.seat x) a) (d (Y.seat x) b) → Prop

namespace Wheel
variable {X Y e d} (w : Wheel X Y e d)

structure Spoke (x) (a b) where
  l : IsoA (e (X.seat x) a) (e (X.seat x) b)
  r : IsoA (d (Y.seat x) a) (d (Y.seat x) b)
  link : w.link x l.hom r.hom
  inv : w.link x l.inv r.inv

variable {p}

structure Smooth (p : T → A) : Prop where
  maps (x) {a b} (f : Mor a b) : w.link x (e.map (aid _) f) (d.map (aid _) f)
  seq {x} {a b c} {l : Mor (e (X.seat x) a) (e (X.seat x) b)} {r}
      {l' : Mor _ (e (X.seat x) c)} {r'} :
    w.link x l r → w.link x l' r' → w.link x (l ≫ₐ l') (r ≫ₐ r')
  spoke {x y} (f : Mor (X.seat x) (X.seat y)) (g : Mor (Y.seat x) (Y.seat y)) (a) :
    ∃ t, ∃ i : w.Spoke x a (p t), ∃ j : w.Spoke y a (p t),
      e.map f (aid a) ≫ₐ j.l.hom = i.l.hom ≫ₐ e.map f (aid (p t)) ∧
      d.map g (aid a) ≫ₐ j.r.hom = i.r.hom ≫ₐ d.map g (aid (p t))

variable (F : AF C.triCat.ac D.triCat.ac)

structure Spool (p : T → A) where
  app (x t) : IsoA (d (Y.seat x) (p t)) (F (e (X.seat x) (p t)))
  link {x t u l r} : w.link x l r →
    r ≫ₐ (app x u).hom = (app x t).hom ≫ₐ F.map l
  edge {x y} (f : G.edge x y) (t) :
    d.map (Y.speak f) (aid (p t)) ≫ₐ (app y t).hom =
      (app x t).hom ≫ₐ F.map (e.map (X.speak f) (aid (p t)))

variable {w F}

lemma extend (h : w.Smooth p) (s : w.Spool F p) :
    ∃ S : w.Spool F id, ∀ x t, S.app x (p t) = s.app x t := by
  have get x a : ∃ t, Nonempty (w.Spoke x a (p t)) := by
    obtain ⟨t,i,_⟩ := h.spoke (x := x) (aid _) (aid _) a
    exact ⟨t,⟨i⟩⟩
  choose t i using get
  let k x a := (i x a).some
  let f x a := (k x a).r.trans ((s.app x (t x a)).trans (F.iso (k x a).l.symm))
  have agree x t : f x (p t) = s.app x t := by
    apply IsoA.ext
    dsimp [f]
    rw [raₐ% s.link (k x _).link, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid]
  have link {x a b l r} (z : w.link x l r) :
      r ≫ₐ (f x b).hom = (f x a).hom ≫ₐ F.map l := by
    have g := s.link (h.seq (k x a).inv (h.seq z (k x b).link))
    simp only [Mor.seq_assoc] at g
    apply (k x a).r.inv_isIso.cancel_left.mp
    dsimp [f]
    rw [raₐ% g, ← AF.map_seq, Mor.seq_assoc, Mor.seq_assoc,
      IsoA.hom_inv, Mor.seq_aid, AF.map_seq, Mor.seq_assoc,
      raₐ% IsoA.inv_hom, Mor.seq_assoc]
  refine ⟨⟨f,@link, ?_⟩,agree⟩
  intro x y e a
  obtain ⟨t,i,j,l,r⟩ := h.spoke (X.speak e) (Y.speak e) a
  apply (F.map_isIso j.l.hom_isIso).cancel_right.mp
  dsimp only [id]
  rw [Mor.seq_assoc, ← link j.link, raₐ% r, agree, s.edge, ← agree, raₐ% link i.link,
    ← AF.map_seq, ← l, AF.map_seq, Mor.seq_assoc]

lemma tune (h : w.Smooth p) (S : w.Spool F id)
    (g : ∀ x, IsoA (F (X.seat x)) (Y.seat x))
    (map : ∀ {x y} (f : G.edge x y),
      F.map (X.speak f) ≫ₐ (g y).hom = (g x).hom ≫ₐ Y.speak f) :
    ∃ m : Tune X e d F, ∀ x t,
      (m.app x t).hom = d.map (g x).hom (aid _) ≫ₐ (S.app x t).hom := by
  refine ⟨⟨fun x a => ((d.right a).iso (g x)).trans (S.app x a), ?_, ?_⟩,fun _ _ => rfl⟩
  · intro x y f a
    change _ ≫ₐ d.map _ _ ≫ₐ _ = (d.map _ _ ≫ₐ _) ≫ₐ _
    rw [← raₐ% d.map_seq, map, raₐ% d.map_seq, Mor.seq_assoc]
    exact congrArg _ (S.edge f a)
  · intro x a b u
    change _ ≫ₐ d.map _ _ ≫ₐ _ = (d.map _ _ ≫ₐ _) ≫ₐ _
    erw [Mor.seq_assoc, ← S.link (h.maps x u),
      ← raₐ% d.map_seq, ← raₐ% d.map_seq, Mor.aid_seq,
      Mor.aid_seq, Mor.seq_aid, Mor.seq_aid]

end Wheel
end OAI.NumberTheory.Langlands.LatticeModifications.Tale
