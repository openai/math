module

public import OAI.NumberTheory.Langlands.DG.Mist.Panes

/-!
# Tombolo of comparisons

We ask that for each countable diagram, eventually the wavery
comparison lifts to a diagram isomorphism.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open DG _root_.CategoryTheory Filter
open scoped Ac

variable {C : DGCat.{0}} [Stable C] {A : Ac.{0}} [Tensor A]
    (e : Performance C A) (a b : A)

abbrev Tie := ∀ x, IsoA (e.action x a) (e.action x b)

/-- Acting by `a` or `b` on a diagram gives isomorphic results,
with actual isomorphism at all vertices as specified. -/
def Peal (u : Tie e a b) {K : Shape} (x : Diag K C) : Prop :=
  ∃ f : (e.actor a).comp x ≅ (e.actor b).comp x,
    ∀ v, atV f.hom v = (u (x.ob v)).hom

structure Tremolo {I : Type} (l : Filter I) (u : I → Tie e a b) : Prop where
  natural {x y} (f : Mor x y) : ∀ᶠ i in l,
    e.action.map f (aid a) ≫ₐ (u i y).hom = (u i x).hom ≫ₐ e.action.map f (aid b)
  peal {K : Shape} : K.Little → ∀ x : Diag K C, ∀ᶠ i in l, Peal e a b (u i) x

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {e b} {u : Tie e (tUnit A) b} {K : Shape} {x : Diag K C}

private lemma unit (e : Performance C A) :
    ∃ i : C.eta ≅ e.actor (tUnit A), ∀ v, atV i.hom v = (e.action.unit v).inv := by
  obtain ⟨i,h⟩ := OverAF.promoted_iso e.perform.unit
  exact ⟨i.symm, fun v => congrArg (fun f => (f.app v).inv) h⟩

lemma Peal.ring (h : Peal e _ _ u x) :
    ∃ f : x ≅ (e.actor b).comp x, ∀ v,
      atV f.hom v = ((e.action.unit (x.ob v)).inv ≫ₐ (u (x.ob v)).hom) := by
  obtain ⟨g,h⟩ := h
  obtain ⟨i,z⟩ := unit e
  refine ⟨(Aligned.changeIso (preMap x i.hom) (DGCat.Obj.eta_comp _) rfl) ≪≫ g, fun v => ?_⟩
  rw [Iso.trans_hom,atV_comp,h,
    ((changeIso_aligned (preMap x i.hom) (DGCat.Obj.eta_comp _) rfl).vertex v).eq,
    atV_preMap,z]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
