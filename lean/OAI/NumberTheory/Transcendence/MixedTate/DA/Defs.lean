module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tests
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# Finite presentation of effective geometric motives

The category `DAgm k` used in this project is the category of
(non-idempotent-completed) **effective** rational geometric motives.
Our conventions for Voevodsky motives: rational étale, without transfers.

We give the finite-presentation definition here:
localization of finite formal cell complexes on smooth schemes,
inverting maps with cone in the thick hull of four types of relations
(rationalization, Nisnevich and Galois, A¹).

No Tate stabilization or heart here. The key property we will prove
is that this finite presentation includes fully faithfully in
the usual big category defined on presheaf complexes with étale descent.

API:
* `DAgm.W k`: the weak equivalences (on cells).
* `DAgm k`, objects simply wrappers with field `cell`.
* `DAgm.Q k` functor from cells (localization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k]

namespace SmFT

/-- Slight variant of a Galois cover. `σ` needn't be presented as
a group action (nor do we require automorphisms); on each fiber it
lists all points from any one point, and averaging (for nonempty finite `I`)
projects onto invariants in cohomology. A constant finite-group étale
torsor satisfies these conditions. -/
structure Gal {X Y : SmFT k} (p : Y ⟶ X) {I : Type}
    (σ : I → (Y ⟶ Y)) : Prop where
  fin : IsFinite p.base.hom
  etale : Etale p.base.hom
  surj : Surjective p.base.hom
  over (i : I) : σ i ≫ p = p
  perm (i : I) : ∃ e : Equiv.Perm I, ∀ j, σ i ≫ σ j = σ (e j)
  transitive {K : Type} [Field K] (x y : Y.X.pt K)
    (h : p.base.hom.pt x = p.base.hom.pt y) : ∃! i, (σ i).base.hom.pt x = y

lemma pb_comm {X Y U V : SmFT k} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}
    (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
    a ≫ i = b ≫ p := by
  apply Hom.ext
  ext
  exact h.w

end SmFT

namespace DAgm

open Cell

/-- Finite relations in geometric motives. -/
inductive Test : Cell (SmFT k) → Prop
  | rat (A) (n : ℕ) (hn : n ≠ 0) : Test (cone (n • 𝟙 A))
  | empty (X : SmFT k) (h : IsEmpty X.X) : Test (single X)
  | nis {X Y U V : SmFT k} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}
      (e : IsNisExcision i.base.hom p.base.hom)
      (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
      Test (cone (pairMap b i a p (SmFT.pb_comm h)))
  | gal {X Y : SmFT k} {p : Y ⟶ X} {I : Type} [Fintype I] [Nonempty I]
      {σ : I → (Y ⟶ Y)} (h : SmFT.Gal p σ) :
      Test (cone (galMap p σ h.over))
  | line (X : SmFT k) : Test (pair (SmFT.fst X (SmFT.line k)))

/-- Null cells in geometric motives. -/
abbrev Null : Cell (SmFT k) → Prop := Thick Test

/-- Weak equivalences in the finite presentation. -/
def W (k : Type) [Field k] : MorphismProperty (Cell (SmFT k)) :=
  fun _ _ f => Null (cone f)

end DAgm

/-- Effective rational geometric motives (before summands). The
category is the localization of cells at `DAgm.W`. Wrapper object. -/
structure DAgm (k : Type) [Field k] where
  cell : Cell (SmFT k)

namespace DAgm

structure Hom (M N : DAgm k) where
  val : (W k).Q.obj M.cell ⟶ (W k).Q.obj N.cell

lemma Hom.inj {M N : DAgm k} {f g : Hom M N} (h : f.val = g.val) : f = g :=
  congrArg Hom.mk h

instance : Category.{1} (DAgm k) where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.val ≫ g.val⟩
  id_comp _ := Hom.inj (Category.id_comp _)
  comp_id _ := Hom.inj (Category.comp_id _)
  assoc _ _ _ := Hom.inj (Category.assoc ..)

/-- Localization functor from cells to motives. -/
@[implicit_reducible] def Q (k : Type) [Field k] : Cell (SmFT k) ⥤ DAgm k where
  obj A := ⟨A⟩
  map f := ⟨(W k).Q.map f⟩
  map_id _ := Hom.inj ((W k).Q.map_id _)
  map_comp _ _ := Hom.inj ((W k).Q.map_comp ..)

@[simp] lemma cell_Q_obj (A) : ((Q k).obj A).cell = A := rfl

lemma Q_obj_cell (M : DAgm k) : (Q k).obj M.cell = M := rfl

lemma Q_obj_surjective (k : Type) [Field k] : Function.Surjective (Q k).obj :=
  fun M => ⟨M.cell,rfl⟩

end DAgm
end OAI.NumberTheory.Transcendence
