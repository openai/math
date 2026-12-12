module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism
public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Splitting chains on disjoint unions

* `bijective_chain_sum`: chains of a disjoint union.
* `Labels`: application to categories split up by labels constant on arrows.
* For the maximal subgroupoid (`Core C`), `autClass` from the homology of
  any object's automorphism group. `core_induction`, `coreDesc`
  (mapping out via data compatible with change of basepoint).
-/

public section
noncomputable section
open CategoryTheory Simplicial

universe u v

namespace OAI.NumberTheory.Transcendence.SC
open Cx

section Chain

variable {I : Type*} {X : I → SSet.{u}} {Y : SSet.{u}}
  (A : Type*) [AddCommGroup A] (incl : ∀ a, X a ⟶ Y)

/-- Levelwise, the maps give a disjoint union decomposition. -/
@[expose]
def IsPartition : Prop :=
  ∀ n, Function.Bijective fun x : (Σ a, X a _⦋n⦌) => (incl x.1).app _ x.2

lemma bijective_chain_sum (h : IsPartition incl) (i : ℤ) :
    Function.Bijective ((sum.desc fun a => chainMap A (incl a)).f i) := by
  constructor
  · let e (n) : (Σ a, X a _⦋n⦌) ≃ Y _⦋n⦌ := Equiv.ofBijective _ (h n)
    let g {n : ℕ} (hi : -(n:ℤ) = i) (x : Σ a, X a _⦋n⦌) :=
      ((sum.ι (fun a => chain A (X a)) x.1).f i).comp (single (X x.1) hi x.2)
    let f := singleDesc (A := A) Y fun {n} hi y => g hi ((e n).symm y)
    apply Function.LeftInverse.injective (g := f)
    intro z
    induction z using sum.induction with
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁,h₂]
    | incl a z =>
      rw [sum.desc_ι_f]
      induction z using chain_induction with
      | zero => simp
      | add _ _ h₁ h₂ => simp [h₁,h₂]
      | single n hi x =>
        rw [chainMap_single, singleDesc_single]
        rw [show (incl a).app _ x = e n ⟨a, x⟩ from rfl, Equiv.symm_apply_apply]
        rfl
  · intro z
    induction z using chain_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨x,rfl⟩ := h₁; obtain ⟨y,rfl⟩ := h₂; exact ⟨_, map_add _ x y⟩
    | single n hi y c =>
      obtain ⟨⟨a,x⟩,rfl⟩ := (h n).2 y
      exact ⟨_, (sum.desc_ι_f ..).trans (chainMap_single ..)⟩

lemma qiso_chain_sum (h : IsPartition incl) :
    (sum.desc fun a => chainMap A (incl a)).Qiso :=
  Hom.qiso_of_bijective _ (bijective_chain_sum A incl h)

end Chain

section Category

variable {C : Type u} [Category.{v} C]

/-- Projection of functors into a full subcategory is injective. -/
lemma comp_subcategory_injective (P : ObjectProperty C)
    (J : Type*) [Category* J] :
    Function.Injective fun F : J ⥤ P.FullSubcategory => F ⋙ P.ι := by
  suffices ∀ (F G : J ⥤ C), F = G → ∀ h h', P.lift F h = P.lift G h' from
    fun F G e => this _ _ e (fun j => (F.obj j).2) (fun j => (G.obj j).2)
  rintro _ _ rfl _ _
  rfl

/-- Labels on objects, constant on arrows. -/
structure Labels (C : Type*) [Category* C] (I : Type*) where
  label : C → I
  agree {x y} (f : x ⟶ y) : label x = label y

namespace Labels

variable {I : Type*} (l : Labels C I)

abbrev part (a : I) : ObjectProperty C := fun x => l.label x = a

lemma partition : IsPartition fun a => nerveMap (l.part a).ι := by
  intro n
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    obtain rfl : a = b := ((x.obj 0).2.symm.trans
      (congrArg (fun z => l.label (z.obj 0)) e)).trans (y.obj 0).2
    rw [show x = y from comp_subcategory_injective _ _ e]
  · intro z
    exact ⟨⟨_, (l.part _).lift z (fun j => (l.agree (z.map (homOfLE (Fin.zero_le j)))).symm)⟩, rfl⟩

lemma qiso : (sum.desc fun a => barMap (l.part a).ι).Qiso :=
  qiso_chain_sum _ _ l.partition

variable {D : I → Type u} [∀ a, Category.{v} (D a)] (F : ∀ a, D a ⥤ C)

/-- Direct sum criterion for bar homology. -/
lemma qiso_of_parts (hl : ∀ a x, l.label ((F a).obj x) = a)
    (hq : ∀ a, (barMap ((l.part a).lift (F a) (hl a))).Qiso) :
    (sum.desc fun a => barMap (F a)).Qiso := by
  let G (a) := (l.part a).lift (F a) (hl a)
  have : (sum.desc fun a => barMap (F a)) =
      (sum.desc fun a => barMap (l.part a).ι).comp (sum.map fun a => barMap (G a)) :=
    sum.hom_ext fun a => by
      rw [sum.desc_ι, Hom.comp_assoc, sum.map_ι, ← Hom.comp_assoc, sum.desc_ι, ← barMap_comp]
      rfl
  exact this.symm ▸ l.qiso.comp (sum.qiso_map _ hq)

end Labels

end Category

section Core

variable {C D : Type} [SmallCategory C] [SmallCategory D]

@[expose]
def autIncl (x : C) : SingleObj (Aut x) ⥤ Core C where
  obj _ := .mk x
  map g := .mk g
  map_id _ := rfl
  map_comp _ _ := rfl

instance (x : C) : (autIncl x).Full where
  map_surjective f := ⟨f.iso, rfl⟩

instance (x : C) : (autIncl x).Faithful where
  map_injective h := congrArg CoreHom.iso h

/-- Map from the homology of an automorphism group. -/
abbrev autClass (x : C) (i : ℤ) : (bar (SingleObj (Aut x))).H i →+ (bar (Core C)).H i :=
  (barMap (autIncl x)).H i

variable {x y : C} {i : ℤ}

lemma autClass_map (F : C ⥤ D) (z : (bar (SingleObj (Aut x))).H i) :
    (barMap F.core).H i (autClass x i z) =
      autClass (F.obj x) i ((barMap (F.mapAut x).toFunctor).H i z) := by
  simp only [autClass, ← AddMonoidHom.comp_apply, ← Hom.comp_H, ← barMap_comp]
  rfl

lemma autClass_conj (e : x ≅ y) (z : (bar (SingleObj (Aut x))).H i) :
    autClass y i ((barMap e.conjAut.toMonoidHom.toFunctor).H i z) = autClass x i z := by
  let η : autIncl x ⟶ e.conjAut.toMonoidHom.toFunctor ⋙ autIncl y :=
    SingleObj.natTrans ⟨e⟩ (fun g => CoreHom.ext (by
      change g ≪≫ e = e ≪≫ e.conjAut g
      rw [Iso.conjAut_apply]; simp))
  rw [autClass, ← AddMonoidHom.comp_apply, ← Hom.comp_H, ← barMap_comp, ← barMap_H_nat η]

abbrev IsoClasses (C : Type) [SmallCategory C] := Quotient (isIsomorphicSetoid C)

lemma isoClasses_out (x : C) :
    Nonempty (x ≅ (Quotient.mk (isIsomorphicSetoid C) x).out) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid C) x)).symm

/-- Sum over representatives is a quasi-isomorphism. -/
lemma qiso_core :
    (sum.desc fun a : IsoClasses C => barMap (autIncl a.out)).Qiso := by
  let l : Labels (Core C) (IsoClasses C) :=
    ⟨fun x => Quotient.mk _ x.of, fun f => Quotient.sound ⟨f.iso⟩⟩
  apply l.qiso_of_parts _ (fun a _ => a.out_eq)
  intro a
  let F := autIncl a.out
  let G := (l.part a).lift F (fun _ => a.out_eq)
  have : F.Faithful := inferInstanceAs (autIncl a.out).Faithful
  have : F.Full := inferInstanceAs (autIncl a.out).Full
  have : G.IsEquivalence := {
    faithful := ⟨fun h => F.map_injective (congrArg (fun f => (l.part a).ι.map f) h)⟩
    full := ⟨fun g => by
      obtain ⟨f, hf⟩ := F.map_surjective ((l.part a).ι.map g)
      exact ⟨f, (l.part a).ι.map_injective hf⟩⟩
    essSurj := ⟨fun y => by
      obtain ⟨e⟩ : Nonempty (a.out ≅ y.obj.of) :=
        Quotient.exact (a.out_eq.trans y.property.symm)
      exact ⟨(), ⟨(l.part a).isoMk (Core.isoMk e)⟩⟩⟩ }
  exact barMap_qiso G

@[elab_as_elim]
lemma core_induction {p : (bar (Core C)).H i → Prop} (z : (bar (Core C)).H i)
    (zero : p 0)
    (add : ∀ z w, p z → p w → p (z+w))
    (autClass : ∀ (x : C) z, p (autClass x i z)) :
    p z := by
  obtain ⟨w,rfl⟩ := (qiso_core i).2 z
  induction w using sum.H_induction with
  | zero => rwa [map_zero]
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'
  | incl => rw [sum.desc_ι_H]; apply autClass

lemma injective_autClass (x : C) (i : ℤ) : Function.Injective (autClass x i) := by
  have rep (a : IsoClasses C) : Function.Injective (autClass a.out i) := by
    intro z w h
    have aux := (qiso_core (C := C) i).1
    let T (b : IsoClasses C) := bar (SingleObj (Aut b.out))
    have : (sum.ι T a).H i z = (sum.ι T a).H i w := by
      apply aux; rw [sum.desc_ι_H, sum.desc_ι_H]; exact h
    rw [← sum.π_ι_H (X := T) (a := a) z, this, sum.π_ι_H]
  obtain ⟨e⟩ := isoClasses_out x
  intro z w h
  rw [← autClass_conj e, ← autClass_conj e w] at h
  exact (barMap_qiso e.conjAut.toSingleObjEquiv.functor i).1 (rep _ h)

variable {V : Type*} [AddCommGroup V]
  (f : ∀ x : C, (bar (SingleObj (Aut x))).H i →+ V)
  (h : ∀ {x y} (e : x ≅ y) z, f y ((barMap e.conjAut.toMonoidHom.toFunctor).H i z) = f x z)

/-- Descend an additive map to core homology. -/
def coreDesc (_h : ∀ {x y} (e : x ≅ y) z,
    f y ((barMap e.conjAut.toMonoidHom.toFunctor).H i z) = f x z) :
    (bar (Core C)).H i →+ V :=
  (sum.HDesc fun a : IsoClasses C => f a.out).comp
    (AddEquiv.ofBijective _ (qiso_core i)).symm.toAddMonoidHom

@[simp]
lemma coreDesc_autClass (z : (bar (SingleObj (Aut x))).H i) :
    coreDesc f h (autClass x i z) = f x z := by
  have rep (a : IsoClasses C) w : coreDesc f h (autClass a.out i w) = f a.out w := by
    let E := AddEquiv.ofBijective _ (qiso_core (C := C) i)
    have eq : E ((sum.ι _ a).H i w) = autClass a.out i w := sum.desc_ι_H _ _
    rw [← eq]
    change sum.HDesc _ (E.symm (E _)) = _
    rw [AddEquiv.symm_apply_apply, sum.HDesc_ι]
  obtain ⟨e⟩ := isoClasses_out x
  rw [← autClass_conj e, rep, h]

lemma core_ext {F : Type*} [FunLike F ((bar (Core C)).H i) V]
    [AddMonoidHomClass F ((bar (Core C)).H i) V] {u v : F}
    (eq : ∀ (x : C) z, u (autClass x i z) = v (autClass x i z)) :
    u = v := by
  apply DFunLike.ext
  intro z
  induction z using core_induction with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h,h']
  | autClass => apply eq

end Core

end OAI.NumberTheory.Transcendence.SC
