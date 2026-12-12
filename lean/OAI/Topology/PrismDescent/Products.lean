import OAI.CategoryTheory.DG.NerveProducts
import OAI.CategoryTheory.DG.SimplexTest
import OAI.Topology.PrismDescent.Deformations

/-!
Finite products, coproducts and postcomposition act on the resolutions used for prism descent.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG

open _root_.CategoryTheory Category Functor Opposite Limits

variable {I J : Type} [SmallCategory I] [SmallCategory J] {α : Type}

def diagramProduct (X : α → I ⥤ Type) : I ⥤ Type where
  obj i := ∀ a, (X a).obj i
  map f := ↾fun x a => (X a).map f (x a)
  map_id i := ConcreteCategory.hom_ext _ _ fun _ => funext fun a =>
    ConcreteCategory.congr_hom ((X a).map_id i) _
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => funext fun a =>
    ConcreteCategory.congr_hom ((X a).map_comp f g) _

def diagramSum (X : α → I ⥤ Type) : I ⥤ Type where
  obj i := Σ a, (X a).obj i
  map f := ↾fun x => ⟨x.1, (X x.1).map f x.2⟩
  map_id i := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((X x.1).map_id i) _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((X x.1).map_comp f g) _)

def diagramProduct.map {X Y : α → I ⥤ Type} (f : ∀ a, X a ⟶ Y a) :
    diagramProduct X ⟶ diagramProduct Y where
  app i := ↾fun x a => (f a).app i (x a)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun _ => funext fun a =>
    ConcreteCategory.congr_hom ((f a).naturality g) _

def diagramSum.map {X Y : α → I ⥤ Type} (f : ∀ a, X a ⟶ Y a) : diagramSum X ⟶ diagramSum Y where
  app i := ↾fun x => ⟨x.1, (f x.1).app i x.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((f x.1).naturality g) _)

section

variable (X : α → I ⥤ Type)

def diagramProduct.fan : Fan X :=
  Fan.mk (diagramProduct X) fun a => {
    app := fun _ => ↾fun x => x a
    naturality := fun _ _ _ => rfl
  }

def diagramProduct.limit : IsLimit (diagramProduct.fan X) :=
  Fan.IsLimit.mk _ (fun s => {
    app := fun i => ↾fun x a => (s.proj a).app i x
    naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x => funext fun a =>
      ConcreteCategory.congr_hom ((s.proj a).naturality g) x
  }) (fun _ _ => rfl) (fun _ _ h =>
    NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun x => funext fun a =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (h a) i) x))

def diagramSum.fan : Cofan X :=
  Cofan.mk (diagramSum X) fun a => {
    app := fun _ => ↾fun x => ⟨a, x⟩
    naturality := fun _ _ _ => rfl
  }

def diagramSum.colimit : IsColimit (diagramSum.fan X) :=
  Cofan.IsColimit.mk _ (fun s => {
    app := fun i => ↾fun x => (s.inj x.1).app i x.2

    naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom ((s.inj x.1).naturality g) x.2
  }) (fun _ _ => rfl) (fun _ _ h =>
    NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (h x.1) i) x.2))

end

lemma diagramProduct.weakEq [Finite α] {X Y : α → SmallSSet} (f : ∀ a, X a ⟶ Y a)
    (h : ∀ a, WeakEq (f a)) : WeakEq (C := SmallSSet) (diagramProduct.map f) := by
  have := SimplicialHomotopy.weakEq_finite_products
  exact MorphismProperty.IsStableUnderLimitsOfShape.condition (W := equivs SmallSSet)
    _ _ _ _ (diagramProduct.limit X) (diagramProduct.limit Y) (Discrete.natTrans (fun _ => f _))
    (fun _ => h _) _ (fun _ => rfl)

lemma diagramSum.weakEq {X Y : α → SmallSSet} (f : ∀ a, X a ⟶ Y a)
    (h : ∀ a, WeakEq (f a)) : WeakEq (C := SmallSSet) (diagramSum.map f) :=
  (SimplicialHomotopy.weakEq_coprod α).condition _ _ _ _ (diagramSum.colimit X)
    (diagramSum.colimit Y)
    (Discrete.natTrans (fun _ => f _)) (fun _ => h _) _ (fun _ => rfl)

variable {w : SimplexCategoryᵒᵖ ⥤ I}
  {X : α → I ⥤ Type} {Y : α → J ⥤ Type}

lemma DiscreteHocolimEquiv.pi [Finite α] (hw : HomotopyFinal w)
    (u : I ⥤ J) (hu : HomotopyFinal (w ⋙ u)) (f : ∀ a, X a ⟶ u ⋙ Y a)
    (h : ∀ a, DiscreteHocolimEquiv u (f a)) :
    DiscreteHocolimEquiv (Y := diagramProduct Y) u (diagramProduct.map f) :=
  (hw.test_over u hu _).mpr (diagramProduct.weakEq (fun a => whiskerLeft w (f a))
    (fun a => (hw.test_over u hu _).mp (h a)))

lemma DiscreteHocolimEquiv.sum (hw : HomotopyFinal w)
    (u : I ⥤ J) (hu : HomotopyFinal (w ⋙ u)) (f : ∀ a, X a ⟶ u ⋙ Y a)
    (h : ∀ a, DiscreteHocolimEquiv u (f a)) :
    DiscreteHocolimEquiv (Y := diagramSum Y) u (diagramSum.map f) :=
  (hw.test_over u hu _).mpr (diagramSum.weakEq (fun a => whiskerLeft w (f a))
    (fun a => (hw.test_over u hu _).mp (h a)))

end CategoryTheory.DG

namespace Topology.PrismDescent.LabelSystem

open _root_.CategoryTheory Functor Opposite OAI.CategoryTheory.DG

def Resolving {X : Plots} (F : LabelSystem X) := DiscreteHocolimEquiv base F.aug

variable {α : Type} {X : α → Plots} (F : ∀ a, LabelSystem (X a))

def pi : LabelSystem (diagramProduct X) where
  labels := diagramProduct (fun a => (F a).labels)
  over := diagramProduct.map (fun a => (F a).over)
  rel x y := ∀ a, (F a).rel (x a) (y a)
  refl _ a := (F a).refl _
  trans h k a := (F a).trans (h a) (k a)
  same h := funext fun a => (F a).same (h a)
  mono g _ _ h a := (F a).mono g (h a)

def distribute : (pi F).flags ⟶ diagramProduct (fun a => (F a).flags) where
  app _ := ↾fun x a => ⟨fun i => x.val i a, fun _ _ h => x.prop _ _ h a⟩
  naturality _ _ _ := rfl

lemma Resolving.pi [Finite α] (h : ∀ a, (F a).Resolving) : (pi F).Resolving := by
  have : IsIso (distribute F) := ⟨⟨{
    app := fun _ => ↾fun x => ⟨fun i a => (x a).val i, fun _ _ h a => (x a).prop _ _ h⟩
    naturality := fun _ _ _ => rfl
  }, rfl, rfl⟩⟩
  have eq : (LabelSystem.pi F).aug = distribute F ≫ diagramProduct.map (fun a => (F a).aug) := rfl
  unfold Resolving
  rw [eq, DiscreteHocolimEquiv.pre_iff (Resolves.iso _)]
  exact DiscreteHocolimEquiv.pi homotopyFinal_prism_pair base homotopyFinal_prism _ h

inductive SumRel {P : Prism} :
    (Σ a, (F a).Label P) → (Σ a, (F a).Label P) → Prop where
  | mk {a : α} {x y : (F a).Label P} : (F a).rel x y → SumRel ⟨a,x⟩ ⟨a,y⟩

def sum : LabelSystem (diagramSum X) where
  labels := diagramSum (fun a => (F a).labels)
  over := diagramSum.map (fun a => (F a).over)
  rel := SumRel F
  refl _ := .mk ((F _).refl _)
  trans h k := by
    cases h with | mk h =>
    cases k with | mk k =>
    exact .mk ((F _).trans h k)
  same h := by
    cases h with
    | mk h => exact congrArg (Sigma.mk _) ((F _).same h)
  mono g _ _ h := by
    cases h with
    | mk h => exact .mk ((F _).mono g h)

def includeFlags : diagramSum (fun a => (F a).flags) ⟶ (sum F).flags where
  app _ := ↾fun x => ⟨fun i => ⟨x.1, x.2.val i⟩, fun _ _ h => .mk (x.2.prop _ _ h)⟩
  naturality _ _ _ := rfl

lemma SumRel.right {P : Prism} {a : α} {x : (F a).Label P} {y : (sum F).Label P}
    (h : (sum F).rel ⟨a, x⟩ y) : ∃ z, y = ⟨a, z⟩ := by
  cases h; exact ⟨_, rfl⟩

lemma sum_rel {P : Prism} {a : α} {x y : (F a).Label P} :
    (sum F).rel ⟨a, x⟩ ⟨a, y⟩ ↔ (F a).rel x y :=
  ⟨fun h => by cases h; assumption, fun h => .mk h⟩

lemma includeFlags_iso : IsIso (includeFlags F) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun J =>
    (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    have eq (i) : (⟨a, x.val i⟩ : (sum F).Label _) = ⟨b, y.val i⟩ :=
      congrFun (congrArg Subtype.val h) i
    have tag : a = b := congrArg Sigma.fst (eq 0)
    subst b
    exact congrArg (Sigma.mk a)
      (Subtype.ext (funext fun i => eq_of_heq (Sigma.mk.inj (eq i)).2))
  · intro x
    let a := (x.val 0).fst
    choose y hy using fun i => SumRel.right F (a := a) (x.prop _ _ (Fin.zero_le i))
    exact ⟨⟨a, y, fun i j h => (sum_rel F).mp (by
      rw [← hy i, ← hy j]; exact x.prop i j h)⟩,
      Subtype.ext (funext fun i => (hy i).symm)⟩

lemma Resolving.sum (h : ∀ a, (F a).Resolving) : (sum F).Resolving := by
  have := includeFlags_iso F
  have eq : includeFlags F ≫ (LabelSystem.sum F).aug = diagramSum.map (fun a => (F a).aug) := rfl
  unfold Resolving
  rw [← DiscreteHocolimEquiv.pre_iff (Resolves.iso (includeFlags F)), eq]
  exact DiscreteHocolimEquiv.sum homotopyFinal_prism_pair base homotopyFinal_prism _ h

variable {U V : Plots}

def post (f : U ⟶ V) (G : LabelSystem U) : LabelSystem V where
  labels := G.labels
  over := G.over ≫ f
  rel := G.rel
  refl := G.refl
  trans := G.trans
  mono := G.mono
  same h := congrArg (f.app _) (G.same h)

lemma resolving_post {f : U ⟶ V} (h : Resolves f) (G : LabelSystem U) :
    (G.post f).Resolving ↔ G.Resolving := by
  have eq : (G.post f).aug = G.aug ≫ whiskerLeft base f := rfl
  unfold Resolving
  rw [eq]
  exact DiscreteHocolimEquiv.post_iff h

end Topology.PrismDescent.LabelSystem

end

end OAI
