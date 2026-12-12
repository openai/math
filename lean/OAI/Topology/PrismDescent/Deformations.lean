import OAI.CategoryTheory.DG.SimplicialSets
import OAI.Topology.Prism

/-!
Flags of plots and deformations into subfamilies formulate descent on prisms.
-/

namespace OAI.Topology.PrismDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Opposite
open Set Function

abbrev Plots := Prismᵒᵖ ⥤ Type

variable {X Y : Plots} {P Q : Prism}

def Subdivides (f : X ⟶ Y) : Prop :=
  ∀ (P : Prism) (y : Y.obj (op P)) (p : P),
  ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
    ∀ (Q : Prism) (r : Q ⟶ P), range r ⊆ U →
      ∃ x, f.app (op Q) x = Y.map r.op y

structure LabelSystem (X : Plots) where
  labels : Plots
  over : labels ⟶ X
  rel {P : Prism} : labels.obj (op P) → labels.obj (op P) → Prop
  refl {P : Prism} (a : labels.obj (op P)) : rel a a
  trans {P : Prism} {a b c : labels.obj (op P)} :
    rel a b → rel b c → rel a c
  same {P : Prism} {a b : labels.obj (op P)} :
    rel a b → over.app (op P) a = over.app (op P) b
  mono {P Q : Prism} (f : Q ⟶ P) {a b : labels.obj (op P)} :
    rel a b → rel (labels.map f.op a) (labels.map f.op b)

/-- Flag diagram shape. -/
abbrev Shape := SimplexCategoryᵒᵖ × Prismᵒᵖ

abbrev base : Shape ⥤ Prismᵒᵖ := CategoryTheory.Prod.snd ..

namespace LabelSystem

variable (F : LabelSystem X)

abbrev Label (P : Prism) := F.labels.obj (op P)

abbrev Flag (P : Prism) (n : ℕ) :=
  {a : Fin (n+1) → F.Label P // ∀ i j, i ≤ j → F.rel (a i) (a j)}

def flags : Shape ⥤ Type where
  obj J := F.Flag J.2.unop J.1.unop.len
  map {J K} f := ↾fun a =>
    ⟨fun i => F.labels.map f.2 (a.val (f.1.unop i)),
      fun _ _ h => F.mono f.2.unop (a.prop _ _ (f.1.unop.toOrderHom.monotone h))⟩
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext i
    exact ConcreteCategory.congr_hom (F.labels.map_id _) _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext i
    exact ConcreteCategory.congr_hom (F.labels.map_comp _ _) _

def aug : F.flags ⟶ base ⋙ X where
  app J := ↾fun a => F.over.app J.2 (a.val 0)
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro a
    change F.over.app K.2 (F.labels.map f.2 (a.val (f.1.unop 0))) =
      X.map f.2 (F.over.app J.2 (a.val 0))
    have h : F.over.app J.2 (a.val 0) = F.over.app J.2 (a.val (f.1.unop 0)) :=
      F.same (a.prop _ _ (Fin.zero_le _))
    rw [h]
    exact ConcreteCategory.congr_hom (F.over.naturality f.2) _

lemma aug_app (J : Shape) (a : F.flags.obj J) (i) :
    F.aug.app J a = F.over.app J.2 (a.val i) :=
  F.same (a.prop _ _ (Fin.zero_le _))

def dual : LabelSystem X where
  labels := F.labels
  over := F.over
  rel a b := F.rel b a
  refl := F.refl
  trans h k := F.trans k h
  same h := (F.same h).symm
  mono f _ _ h := F.mono f h

def Local : Prop :=
  ∀ (P : Prism) (x : X.obj (op P)) (l : List (F.Label P)),
    (∀ a ∈ l, F.over.app (op P) a = x) →
    ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ (Q : Prism) (r : Q ⟶ P), range r ⊆ U →
        ∃ b : F.Label Q, F.over.app (op Q) b = X.map r.op x ∧
          ∀ a ∈ l, F.rel (F.labels.map r.op a) b

end LabelSystem

/-! Finite deformation principle. -/

def InImage (f : X ⟶ Y) (P : Prism) (y : Y.obj (op P)) : Prop :=
  ∃ x, f.app (op P) x = y

structure Deformation (f : X ⟶ Y) {ι : Type}
    (P : ι → Prism) (y : ∀ i, Y.obj (op (P i))) where
  T : Prism
  s : T
  t : T
  deform (i : ι) : Y.obj (op ((P i).prod T))
  natural (i j : ι) (r : P i ⟶ P j) : Y.map r.op (y j) = y i →
    Y.map (Prism.prodMap r (𝟙 T)).op (deform j) = deform i
  start (i : ι) : Y.map (Prism.onLeft _ s).op (deform i) = y i
  finish (i : ι) : InImage f _ (Y.map (Prism.onLeft _ t).op (deform i))
  keep (i : ι) : InImage f _ (y i) → InImage f _ (deform i)

def ShrinksIntoImage (f : X ⟶ Y) : Prop :=
  ∀ (ι : Type) [Finite ι] (P : ι → Prism) (y : ∀ i, Y.obj (op (P i))),
    Nonempty (Deformation f P y)

open OAI.CategoryTheory.DG

/-- The open descent principles. -/
class Descent : Prop where
  flags {X : Plots} (F : LabelSystem X) (h : F.Local) :
    DiscreteHocolimEquiv (Y := X) base F.aug
  coflags {X : Plots} (F : LabelSystem X) (h : F.dual.Local) :
    DiscreteHocolimEquiv (Y := X) base F.aug
  subdivision {X Y : Plots} (f : X ⟶ Y)
    (inj : ∀ P : Prism, Injective (f.app (op P))) (covers : Subdivides f) :
    Resolves f
  shrinking {X Y : Plots} (f : X ⟶ Y)
    (inj : ∀ P : Prism, Injective (f.app (op P))) (move : ShrinksIntoImage f) :
    Resolves f

end

end OAI.Topology.PrismDescent
