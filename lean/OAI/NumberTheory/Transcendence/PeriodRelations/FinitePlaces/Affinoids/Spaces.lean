module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.RingTheory.RingHom.Etale
public import OAI.NumberTheory.Transcendence.TateAlgebra.Affinoid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra CategoryTheory

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Either a rigid affinoid, or a dagger affinoid.
Concretely: Sp of a K-algebra which is a quotient
of a finite-variable Tate algebra or Washnitzer algebra.
We use the classical convention: its (classical) points
are maximal ideals; we work over an algebraically closed K,
so equivalently, maps to K. -/
structure Space (s : Flavor) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  aff : Aff s K A

namespace Space

attribute [instance] ring alg

variable {X Y Z : Space s K}

/-- Affinoid map: contravariantly, any K-algebra map. -/
structure Hom (X Y : Space s K) where
  algh : Y.A →ₐ[K] X.A

instance : Category (Space s K) where
  Hom := Hom
  id _ := ⟨.id _ _⟩
  comp f g := ⟨f.algh.comp g.algh⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.algh = g.algh) : f = g := congrArg Hom.mk h

@[simp] theorem id_algh (X : Space s K) : (𝟙 X : X ⟶ X).algh = .id _ _ := rfl
@[simp] theorem comp_algh (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).algh = f.algh.comp g.algh := rfl

def hom (f : Y.A →ₐ[K] X.A) : X ⟶ Y := ⟨f⟩
@[simp] theorem hom_algh (f : Y.A →ₐ[K] X.A) : (hom f).algh = f := rfl
@[simp] theorem hom_eta (f : X ⟶ Y) : hom f.algh = f := rfl

def of (A : Type) [CommRing A] [Algebra K A] (h : Aff s K A) : Space s K := ⟨A, h⟩

/-- Classical points for K algebraically closed. -/
abbrev Points (X : Space s K) := X.A →ₐ[K] K

/-- Power-bounded functions, in terms of pointwise bounds. -/
def plus (X : Space s K) : Subring X.A where
  carrier := { f | ∀ x : X.Points, ‖x f‖ ≤ 1 }
  zero_mem' := by simp
  add_mem' {f g} hf hg x := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf x) (hg x))
  neg_mem' {f} hf x := by rw [map_neg, norm_neg]; exact hf x
  one_mem' := by simp
  mul_mem' {f g} hf hg x := by
    rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)).trans (by simpa using hg x)

theorem mem_plus {a : X.A} : a ∈ X.plus ↔ ∀ x : X.Points, ‖x a‖ ≤ 1 := .rfl

theorem Hom.mem_plus (f : X ⟶ Y) {a : Y.A} (ha : a ∈ Y.plus) : f.algh a ∈ X.plus :=
  fun x => ha (x.comp f.algh)

def Hom.plus (f : X ⟶ Y) : Y.plus →+* X.plus :=
  (f.algh.toRingHom.comp Y.plus.subtype).codRestrict _ fun a => f.mem_plus a.property

@[simp] theorem plus_val (f : X ⟶ Y) (a : Y.plus) : (f.plus a : X.A) = f.algh a := rfl

/-- Analytic smoothness via infinitesimal lifting property
on affinoids. -/
def Smooth (X : Space s K) : Prop :=
  ∀ {T T' : Space s K} (i : T ⟶ T'), Function.Surjective i.algh →
    RingHom.ker i.algh ^ 2 = ⊥ → ∀ f : T ⟶ X, ∃ g : T' ⟶ X, i ≫ g = f

/-- Is a binary rational subdomain, i.e. the subdomain
with a single inequality |a| ≤ |b| (and a,b generate
the unit ideal). -/
structure Cut (f : X ⟶ Y) (a b : Y.A) : Prop where
  coprime : IsCoprime a b
  maps (x : X.Points) : ‖x (f.algh a)‖ ≤ ‖x (f.algh b)‖
  lift {T : Space s K} (g : T ⟶ Y) :
    (∀ x : T.Points, ‖x (g.algh a)‖ ≤ ‖x (g.algh b)‖) → ∃! h : T ⟶ X, h ≫ f = g

structure FinEt (f : X ⟶ Y) : Prop where
  finite : f.algh.toRingHom.Finite
  etale : f.algh.toRingHom.Etale

/-- The basis of the étale site we'll work with:
composites of finite étale maps and binary rational subdomains. -/
inductive Et : {X Y : Space s K} → (X ⟶ Y) → Prop
  | finite {X Y : Space s K} {f : X ⟶ Y} : FinEt f → Et f
  | cut {X Y : Space s K} {f : X ⟶ Y} {a b : Y.A} : Cut f a b → Et f
  | comp {X Y Z : Space s K} {f : X ⟶ Y} {g : Y ⟶ Z} : Et f → Et g → Et (f ≫ g)

end Space

/-- A smooth affinoid. -/
structure Sm (s : Flavor) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    extends Space s K where
  smooth : toSpace.Smooth

namespace Sm

variable {X Y Z : Sm s K}

structure Hom (X Y : Sm s K) where
  under : X.toSpace ⟶ Y.toSpace

instance : Category (Sm s K) where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.under ≫ g.under⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem under_ext {f g : X ⟶ Y} (h : f.under = g.under) : f = g := congrArg Hom.mk h

@[simp] theorem id_under (X : Sm s K) : (𝟙 X : X ⟶ X).under = 𝟙 _ := rfl
@[simp] theorem comp_under (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).under = f.under ≫ g.under := rfl

def hom (f : X.toSpace ⟶ Y.toSpace) : X ⟶ Y := ⟨f⟩
@[simp] theorem hom_under (f : X.toSpace ⟶ Y.toSpace) : (hom f).under = f := rfl
@[simp] theorem hom_eta (f : X ⟶ Y) : hom f.under = f := rfl

-- We use f.under.algh for a morphism in Sm.

@[simps]
def forget (s K) [NontriviallyNormedField K] [IsUltrametricDist K] :
    Sm s K ⥤ Space s K where
  obj := toSpace
  map f := f.under
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget s K).Full := ⟨fun f => ⟨⟨f⟩, rfl⟩⟩
instance : (forget s K).Faithful := ⟨fun h => under_ext h⟩

abbrev Et (f : X ⟶ Y) := Space.Et f.under

/-- Covering families in the analytic étale site on smooth affinoids. -/
structure Cover (X : Sm s K) where
  I : Type
  [finite : Finite I]
  U : I → Sm s K
  π (i : I) : U i ⟶ X
  et (i : I) : Et (π i)
  surj (x : X.Points) : ∃ (i : I) (y : (U i).Points), y.comp (π i).under.algh = x

attribute [instance] Cover.finite

end Sm

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
