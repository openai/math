module

public import Mathlib.Order.Filter.Basic
public import OAI.NumberTheory.Langlands.DG.Presented
public import OAI.NumberTheory.Langlands.DG.FullDom

/-!
# Curtains

A common interface to positive restriction/realization for enhanced diagrams
of a given shape. E.g. probe lines (DG.KillSpec over the category of line
complexes); tester packets (generators of the localized category itself);
or ordinary generators of a free stable hull.

For a fixed curtain we have a family of domains satisfying a presentation
property. We need NO compatibility of their relations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

variable (X : Type) [SmallCategory X] [Preadditive X]
  (K : Shape)

/-- Shadows of diagrams, via an ambient generating functor. -/
structure Curtain where
  A : DGCat.{0}
  ι : A.bar.Hom K
  gen : X ⥤ A.Obj
  add : gen.Additive

attribute [instance] Curtain.add

namespace Curtain

variable {X K} (r : Curtain X K) {D : DGCat.{0}}

/-- Test vertex. -/
abbrev vertex (x : X) : K.Obj := r.ι.obj (r.gen.obj x)

/-- Observation functor on diagram category. -/
@[instance_reducible]
def view (D : DGCat.{0}) : Diag K D ⥤ X ⥤ D.Obj :=
  (r.ι.pull D).h ⋙ underlying r.A D ⋙ (Functor.whiskeringLeft _ _ _).obj r.gen

instance (F : Diag K D) : ((r.view D).obj F).Additive := by
  change (r.gen ⋙ DGCat.Obj.h _).Additive
  infer_instance

lemma view_app {F G : Diag K D} (α : F ⟶ G) (x : X) :
    ((r.view D).map α).app x = atV α (r.vertex x) :=
  atV_pull ..


lemma view_comp {C : DGCat.{0}} (F : Diag K C) (G : Enh C D) :
    (r.view D).obj (G.comp F) = (r.view C).obj F ⋙ G.h := by
  change r.gen ⋙ DGCat.Obj.h ((r.ι.pull D).obj _) = _
  rw [DGCat.Obj.pull_comp, DGCat.Obj.comp_h]
  rfl

instance (D : DGCat.{0}) : (r.view D).Additive where
  map_add {_ _ α β} := by
    refine NatTrans.ext (funext fun x => ?_)
    rw [NatTrans.app_add, view_app, view_app, view_app]
    exact (vert D (r.vertex x)).h.map_add

variable (p : X → Prop)

/-- Observation on a domain. -/
@[instance_reducible]
def on (D : DGCat.{0}) : Diag K D ⥤ FullDom p ⥤ D.Obj :=
  r.view D ⋙ (Functor.whiskeringLeft _ _ _).obj (FullDom.inc p)

def Confined (F G : Diag K D) : Prop :=
  ∀ x y, p x → p y → D.NoNeg (F.ob (r.vertex x)) (G.ob (r.vertex y))

variable [Linear ℚ X]

/-- Resolution against an arbitrary stable target. -/
structure Says (neg : (cpx (FullDom p)).Obj → Prop) (D : DGCat.{0}) [Stable D] : Prop where
  generates (F : Diag K D) (s : D.Obj → Prop) (hs : D.triCat.Stable s)
    (h : ∀ x, p x → s (F.ob (r.vertex x))) (i : K.Obj) : s (F.ob i)
  bijective {F G : Diag K D} (h : r.Confined p F G) :
    Function.Bijective ((r.on p D).map (X := F) (Y := G))
  noNeg {F G : Diag K D} (h : r.Confined p F G) : (K ⤇ D).NoNeg F G
  realize (f : FullDom p ⥤ D.Obj) :
    (∃ F, Nonempty ((r.on p D).obj F ≅ f)) ↔
    ∃ P : Enh (cpx (FullDom p)) D, Nonempty (cpx.ι _ ⋙ P.h ≅ f) ∧
      ∀ U, neg U → IsZero (P.ob U)

def Resolves : Prop :=
  ∃ neg, ∀ D, ∀ [Stable D], r.Says p neg D


/-- All filter-large domains resolve. -/
def High (l : Filter X) : Prop :=
  ∀ p : X → Prop, (∀ᶠ x in l, p x) → r.Resolves p

end Curtain

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
