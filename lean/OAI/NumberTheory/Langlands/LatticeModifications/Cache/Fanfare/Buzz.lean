module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Flit
public import OAI.NumberTheory.Langlands.Performance

/-! # Enhanced flickering endomorphisms -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {I : Type*}
  {X Y : DGCat.{0}}
  {A : Ac.{0}} [Tensor A]

/-- Enhances a flittering action for one endomorphism. -/
structure Buzz (d : Filter I) (X : DGCat.{0}) where
  a : Enh X X
  g : a ⟶ a
  χ : I → ∀ x, x ≅ a.h.obj x
  nat {x y} (f : x ⟶ y) :
    ∀ᶠ i in d, f ≫ (χ i y).hom = (χ i x).hom ≫ a.h.map f

variable {d : Filter I}
  (p : Buzz d X) (q : Buzz d Y)

noncomputable def Buzz.flit : Flit d X.Obj where
  a := p.a.h
  g := ⟨atV p.g, fun _ _ f => atV_nat p.g f⟩
  χ := p.χ
  nat := p.nat

/-- Compatible endomorphisms over a functor. -/
def Buzz.Echo (F : X.Obj ⥤ Y.Obj) : Prop :=
  ∀ x, ∃ i : F.obj (p.a.h.obj x) ≅ q.a.h.obj (F.obj x),
    F.map (atV p.g x) ≫ i.hom = i.hom ≫ atV q.g (F.obj x)

variable [Stable X] (e : Performance X A)
  {a : A} (g : Mor a a)

/-- Lift acting endomorphism. -/
noncomputable def hum : e.actor a ⟶ e.actor a :=
  (e.perform.arrow g).choose

lemma hum_g (x : X.triCat.ac) :
    atV (hum e g) x = e.action.map (aid x) g := by
  exact (congrArg (·.app x) (e.perform.arrow g).choose_spec).trans
    (Orch.action_aid_left e.sound x g).symm

def catISO {x y : X.Obj} (i : @IsoA X.triCat.ac x y) : x ≅ y :=
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

variable (d) in
structure Beats (a : A) where
  u : I → ∀ x, IsoA (e.action x (tUnit A)) (e.action x a)
  nat {x y} (f : Mor x y) :
    ∀ᶠ i in d, e.action.map f (aid (tUnit A)) ≫ₐ (u i y).hom =
      (u i x).hom ≫ₐ e.action.map f (aid a)

variable {e} (b : Beats d e a)

namespace Beats

noncomputable def buzz : Buzz d X where
  a := e.actor a
  g := hum e g
  χ i x := catISO ((e.action.unit x).symm.trans (b.u i x))
  nat {x y} f := (b.nat f).mono fun i hi => by
    change (_ : Mor _ _) ≫ₐ _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ (acFunctor (e.actor a).h).map f
    erw [← e.actor_map, Mor.seq_assoc, ← hi, ← Mor.seq_assoc, ← Mor.seq_assoc]
    congr 1
    exact e.action.unitAI.inv_natural f

abbrev note (c : Bool) : Mor a a := if c then g else aid _

lemma step (c : Bool) (x : X.Obj) :
    ((b.buzz g).flit.step c).app x = e.action.map (@aid X.triCat.ac x) (note g c) := by
  cases c
  · exact (e.action.map_aid x a).symm
  · exact hum_g e g x

lemma ratio (i j : I) (c : Bool) (x : X.triCat.ac) :
    (b.buzz g).flit.ratio x i j c =
      (((e.action.unit x).inv ≫ₐ (b.u i x).hom) ≫ₐ
       e.action.map (aid x) (note g c) ≫ₐ
       (b.u j x).inv ≫ₐ (e.action.unit x).hom) := by
  unfold Flit.ratio
  erw [b.step]
  rfl

end Beats

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
