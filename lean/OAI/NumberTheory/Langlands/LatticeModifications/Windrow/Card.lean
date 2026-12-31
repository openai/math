module
public import OAI.NumberTheory.Langlands.DG.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Fluff

/-! # Producing induced module compatibilities -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {J : Graph} (X : J.Rep C.Obj)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

structure Card (s : ActionA C.triCat.ac A) (t : ActionA D.triCat.ac A)
    (F : AF C.triCat.ac D.triCat.ac) where
  app (x a) : IsoA (t (F (X.seat x)) a) (F (s (X.seat x) a))
  edge {x y} (e : J.edge x y) (a) :
    t.map (F.map (X.speak e)) (aid a) ≫ₐ (app y a).hom =
      (app x a).hom ≫ₐ F.map (s.map (X.speak e) (aid a))
  check (w : Dross s t F) :
    (∀ x a, w.app (X.seat x) a = app x a) → ∀ x, w.Laws (X.seat x)

def Dross.card {s : ActionA C.triCat.ac A} {t : ActionA D.triCat.ac A}
    {F : AF C.triCat.ac D.triCat.ac} (w : Dross s t F)
    (near : ∀ x a, ∃ y, Nonempty (IsoA (X.seat y) (s (X.seat x) a)))
    (h : ∀ x, w.Laws (X.seat x)) :
    Card X s t F where
  app x := w.app (X.seat x)
  edge e := w.nat (X.speak e)
  check _ e x := Dross.Laws.like e x (near x) (h x)

variable (s : Play C A) (t : Play D A) (i : Enh C D)

def Can : Prop :=
  ∀ c : Card X s.action t.action (acFunctor i.h),
    ∃ θ, Backed s t i θ ∧ ∀ x a, θ.move (X.seat x) a = c.app x a

lemma Can.lift {r v} (g : r = s.action) (h : v = t.action) (ok : Can X s t i)
    (c : Card X r v (acFunctor i.h)) :
    ∃ θ : r.ModData v (acFunctor i.h), Backed s t i (by
        unfold Follows
        exact g ▸ h ▸ θ) ∧
      ∀ x a, θ.move (X.seat x) a = c.app x a := by
  subst r v; exact ok c

variable {X s t i} {P : Enh C D → Prop}

private lemma fluffy (aud : Audible X P)
    (c : Card X s.action t.action (acFunctor i.h)) (a)
    (l : P ((t.obj a).comp i)) (r : P (i.comp (s.obj a))) :
    ∃ z : (t.obj a).comp i ≅ i.comp (s.obj a), ∀ x, atV z.hom (X.obj x) = (c.app x a).hom := by
  obtain ⟨v,h,k⟩ := aud.lift_iso (F := .basic ((t.obj a).comp i))
    (G := .basic (i.comp (s.obj a))) l r (fun x => c.app x a)
    (by
      intro x y e
      have n := c.edge e a
      rw [Play.right_arrow,Play.right_arrow] at n
      change ((t.obj a).comp i).h.map (X.map e) ≫ _ = _ ≫ (i.comp (s.obj a)).h.map (X.map e)
      rewrite [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map]
      exact n)
  obtain ⟨z,rfl⟩ := OverAF.promoted_iso h
  exact ⟨z,k⟩

lemma can (aud : Audible X P) (slim : Slim s t i)
    (base : P i) (l : ∀ a, P ((t.obj a).comp i)) (r : ∀ a, P (i.comp (s.obj a)))
    (ll : ∀ a b, P (((t.obj b).comp (t.obj a)).comp i)) :
    Can X s t i := by
  intro c
  choose z h using fun a => fluffy aud c a (l a) (r a)
  let p : Fluff s t i := ⟨z⟩
  have hw x a : p.dross.app (X.seat x) a = c.app x a := IsoA.ext (h a x)
  have w := c.check p.dross hw
  let u : Cross s t i := {
    swap := z
    natural f := aud.ext (l _) (r _) (fun x => (p.spectator _ _).mp ((w x).spectator f))
    unit := aud.ext (l _) (by rw [DGCat.Obj.comp_eta]; exact base)
      (fun x => (p.unit _).mp (w x).unit)
    assoc a b := aud.ext (ll a b) (r _) (fun x => (p.assoc _ _ _).mp ((w x).assoc a b)) }
  exact ⟨p.dross.modData (u.laws s t i),⟨slim,u,fun _ _ => rfl⟩,hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
