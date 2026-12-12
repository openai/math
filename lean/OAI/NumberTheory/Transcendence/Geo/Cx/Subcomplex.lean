module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Subcomplexes

A `Subcomplex` A of X coerces to a family of additive subgroups.
Use `A.cx`, `A.quot`, `A.ι`, `A.π`, `A.shortExact`. Term accessors:
`A.val`, `A.sub` (constructor), and `A.π.f`. For scalar action on X,
`[A.Stable R]` activates scalar on subcomplex and quotient.

`A.lift`, `A.desc`, `f.restrict`, `f.mapQuot`; condition
`f.MapsTo A B` unfolds to ∀ ⦃i⦄ ⦃x⦄, ... .
Images/inverse images: `A.map f`, `B.comap f`; `f.ker`, `f.range`.
`p.restrict` restricts a pairing.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

/-- The usual quotient `G ⧸ N` of abelian groups, via a synonym so
we can choose a group structure with tight ℤ-scalar coherence for
complexes over varying rings. (The natural quotient of rings of scalars
is *not* being taken; these are module quotients.) The group structure
is defeq to that of `G ⧸ N` at default transparency. -/
def QuotAb (G : Type*) [AddCommGroup G] (N : AddSubgroup G) : Type _ :=
  G ⧸ N

namespace QuotAb

variable {G : Type*} [AddCommGroup G] {N : AddSubgroup G}

def act (f : G →+ G) (h : ∀ x ∈ N, f x ∈ N) : QuotAb G N → QuotAb G N :=
  QuotientAddGroup.map _ _ f (fun x => h x)

@[implicit_reducible] def actScalar {S : Type*} [Ring S] [Module S G]
    (h : ∀ r : S, ∀ x ∈ N, r • x ∈ N) (r : S) : QuotAb G N → QuotAb G N :=
  act { toFun := fun x => r • x
        map_add' := smul_add r
        map_zero' := smul_zero r } (h r)

instance : AddCommGroup (QuotAb G N) :=
  @HCore.reset _ (inferInstance : AddCommGroup (G ⧸ N))
    (actScalar (fun n _ hx => N.zsmul_mem hx n)) (fun _ _ => rfl)

def mk (N : AddSubgroup G) : G →+ QuotAb G N :=
  QuotientAddGroup.mk' N

lemma surj : Surjective (mk N) := QuotientAddGroup.mk'_surjective _

lemma mk_eq_zero (x : G) : mk N x = 0 ↔ x ∈ N := QuotientAddGroup.eq_zero_iff _

@[implicit_reducible] def module (R : Type*) [Ring R] [Module R G]
    (h : ∀ r : R, ∀ x ∈ N, r • x ∈ N) : Module R (QuotAb G N) :=
  letI : SMul R (QuotAb G N) := ⟨actScalar h⟩
  surj.module R (mk N) (fun _ _ => rfl)

variable {G' : Type*} [AddCommGroup G'] {N' : AddSubgroup G'}

def map (f : G →+ G') (h : ∀ x ∈ N, f x ∈ N') : QuotAb G N →+ QuotAb G' N' :=
  QuotientAddGroup.map _ _ f (fun x => h x)

def lift (f : G →+ G') (h : ∀ x ∈ N, f x = 0) : QuotAb G N →+ G' :=
  QuotientAddGroup.lift _ f (fun x => h x)

@[simp] lemma map_mk (f : G →+ G') (h) (x : G) : map f h (mk N x) = mk N' (f x) := rfl
@[simp] lemma lift_mk (f : G →+ G') (h) (x : G) : lift f h (mk N x) = f x := rfl

end QuotAb

structure Subcomplex (X : Cx) where
  obj (i : ℤ) : AddSubgroup (X.E i)
  d_mem {i j : ℤ} (h : i+1=j) {x : X.E i} : x ∈ obj i → X.d h x ∈ obj j

variable {X : Cx} {Y : Cx} {Z : Cx}
  (A : X.Subcomplex) (B : Y.Subcomplex)
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

namespace Subcomplex

instance : CoeFun (X.Subcomplex) (fun _ => ∀ i, AddSubgroup (X.E i)) := ⟨obj⟩

lemma obj_injective : Injective (obj : X.Subcomplex → _) := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {A A' : X.Subcomplex} (h : ∀ i x, x ∈ A i ↔ x ∈ A' i) : A = A' :=
  obj_injective (funext fun i => SetLike.ext (h i))

instance : LE (X.Subcomplex) := ⟨fun A B => A.obj ≤ B.obj⟩
instance : LT (X.Subcomplex) := ⟨fun A B => A.obj < B.obj⟩
instance : Top (X.Subcomplex) := ⟨⟨fun _ => ⊤, by simp⟩⟩
instance : Bot (X.Subcomplex) := ⟨⟨fun _ => ⊥, by simp⟩⟩
instance : Min (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊓ B i, fun h _ hx => ⟨A.d_mem h hx.1, B.d_mem h hx.2⟩⟩⟩
instance : Max (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊔ B i, by
    intro i j h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.d_mem h hx,_,B.d_mem h hy,(map_add _ _ _).symm⟩⟩⟩
instance : InfSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨅ A ∈ s, A i, by
    intro i j h x
    simp only [AddSubgroup.mem_iInf]
    exact fun hx A m => A.d_mem h (hx A m)⟩⟩
instance : SupSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨆ A ∈ s, A i, by
    intro i j h
    have adj : (⨆ A ∈ s, A i) ≤ (⨆ A ∈ s, A j).comap (X.d h) :=
      iSup₂_le fun A m _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup₂ (f := fun A (_ : A ∈ s) => A j) A m) (A.d_mem h hx)
    exact fun _ hx => adj hx⟩⟩

@[simp] lemma top_obj (i : ℤ) : (⊤ : X.Subcomplex) i = ⊤ := rfl
@[simp] lemma bot_obj (i : ℤ) : (⊥ : X.Subcomplex) i = ⊥ := rfl
@[simp] lemma inf_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊓ A') i = A i ⊓ A' i := rfl
@[simp] lemma sup_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊔ A') i = A i ⊔ A' i := rfl
lemma sInf_obj (s : Set (X.Subcomplex)) (i : ℤ) : sInf s i = ⨅ A ∈ s, A i := rfl
lemma sSup_obj (s : Set (X.Subcomplex)) (i : ℤ) : sSup s i = ⨆ A ∈ s, A i := rfl

instance : CompleteLattice (X.Subcomplex) :=
  obj_injective.completeLattice obj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro; funext; simp [sSup_obj])
    (by intro; funext; simp [sInf_obj]) rfl rfl

@[simp] lemma iInf_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨅ j, A j) i = ⨅ j, A j i := by
  rw [iInf, sInf_obj, iInf_range]

@[simp] lemma iSup_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨆ j, A j) i = ⨆ j, A j i := by
  rw [iSup, sSup_obj, iSup_range]

lemma le_def (A' : X.Subcomplex) : A ≤ A' ↔ ∀ i, A i ≤ A' i := Iff.rfl

@[simp] lemma reindex_mem (h : i=j) (x : X.E i) :
    X.reindex h x ∈ A j ↔ x ∈ A i := by subst j; rfl

/-! ## Subcomplex -/

@[implicit_reducible] def cx : Cx where
  E i := .of (A i)
  d h := ((X.d h).comp (A _).subtype).codRestrict _ (fun x => A.d_mem h x.2)
  d_d _ _ _ := Subtype.ext (d_d ..)

def val : A.cx.E i →+ X.E i := (A i).subtype

@[simp] lemma val_mem (x : A.cx.E i) : A.val x ∈ A i := x.2

@[ext] lemma val_ext {x y : A.cx.E i} (h : A.val x = A.val y) : x = y := Subtype.ext h
lemma val_injective : Injective (A.val (i := i)) := fun _ _ => A.val_ext

def sub (x : X.E i) (hx : x ∈ A i) : A.cx.E i := ⟨x,hx⟩

@[simp] lemma val_sub (x : X.E i) (hx : x ∈ A i) : A.val (A.sub x hx) = x := rfl
@[simp] lemma sub_val (x : A.cx.E i) : A.sub (A.val x) (A.val_mem x) = x := rfl

@[simp] lemma val_d (h : i+1=j) (x : A.cx.E i) :
    A.val (A.cx.d h x) = X.d h (A.val x) := rfl

@[simp] lemma val_reindex (h : i=j) (x : A.cx.E i) :
    A.val (A.cx.reindex h x) = X.reindex h (A.val x) := by subst j; rfl

lemma cycle_iff (x : A.cx.E i) : A.cx.Cycle x ↔ X.Cycle (A.val x) :=
  A.val_injective.eq_iff.symm

def ι : A.cx ⟶ₖ X where
  f _ := A.val
  comm _ _ := rfl

@[simp] lemma ι_f : A.ι.f i = A.val := rfl

lemma mem_iff (x : X.E i) : x ∈ A i ↔ ∃ a, A.val a = x :=
  ⟨fun h => ⟨A.sub x h,rfl⟩, by rintro ⟨_,rfl⟩; exact A.val_mem _⟩

@[simp] lemma cycle_val (x : A.cx.E i) : X.Cycle (A.val x) ↔ A.cx.Cycle x :=
  (A.cycle_iff x).symm

@[simp] lemma cycle_sub (x : X.E i) (hx : x ∈ A i) :
    A.cx.Cycle (A.sub x hx) ↔ X.Cycle x := A.cycle_iff _

def lift (f : Y ⟶ₖ X) (h : ∀ i x, f.f i x ∈ A i) : Y ⟶ₖ A.cx where
  f i := (f.f i).codRestrict _ (h i)
  comm _ _ := A.val_ext (f.comm ..)

@[simp] lemma val_lift (f : Y ⟶ₖ X) (h) (y : Y.E i) :
    A.val ((A.lift f h).f i y) = f.f i y := rfl

@[simp] lemma ι_lift (f : Y ⟶ₖ X) (h) : A.ι.comp (A.lift f h) = f := rfl

lemma ι_cancel {f g : Y ⟶ₖ A.cx} (h : A.ι.comp f = A.ι.comp g) : f = g :=
  Hom.ext fun i x => A.val_ext (congrArg (fun v => v.f i x) h)

/-! ## Quotient -/

@[implicit_reducible] def quot : Cx where
  E i := .of (QuotAb (X.E i) (A i))
  d h := QuotAb.map (X.d h) (fun _ hx => A.d_mem h hx)
  d_d {i j k} h g x := by
    obtain ⟨x,rfl⟩ := QuotAb.surj x
    exact congrArg (QuotAb.mk (A k)) (X.d_d h g x)

def π : X ⟶ₖ A.quot where
  f i := QuotAb.mk (A i)
  comm _ _ := rfl

lemma π_surjective : Surjective (A.π.f i) := QuotAb.surj

@[simp] lemma π_eq_zero (x : X.E i) : A.π.f i x = 0 ↔ x ∈ A i :=
  QuotAb.mk_eq_zero _

lemma π_eq (x y : X.E i) : A.π.f i x = A.π.f i y ↔ x - y ∈ A i := by
  rw [← sub_eq_zero, ← map_sub, A.π_eq_zero]

@[simp] lemma π_val (x : A.cx.E i) : A.π.f i (A.val x) = 0 := (A.π_eq_zero _).mpr (A.val_mem x)

lemma shortExact : ShortExact A.ι A.π where
  inj _ := A.val_injective
  exact _ x := (A.π_eq_zero x).trans (A.mem_iff x)
  surj _ := A.π_surjective

@[simp] lemma π_ι : A.π.comp A.ι = 0 := A.shortExact.comp_eq_zero

def desc (f : X ⟶ₖ Y) (h : ∀ i, ∀ x ∈ A i, f.f i x = 0) : A.quot ⟶ₖ Y where
  f i := QuotAb.lift (f.f i) (h i)
  comm _ z := by
    obtain ⟨x,rfl⟩ := A.π_surjective z
    exact f.comm _ x

@[simp] lemma desc_π (f : X ⟶ₖ Y) (h) : (A.desc f h).comp A.π = f := rfl
@[simp] lemma desc_π_apply (f : X ⟶ₖ Y) (h) (x : X.E i) :
    (A.desc f h).f i (A.π.f i x) = f.f i x := rfl

lemma π_cancel {f g : A.quot ⟶ₖ Y} (h : f.comp A.π = g.comp A.π) : f = g := by
  ext i x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  exact congrArg (fun v => v.f i x) h

instance [Subsingleton (X.E i)] : Subsingleton (A.cx.E i) := A.val_injective.subsingleton
instance [Subsingleton (X.E i)] : Subsingleton (A.quot.E i) := A.π_surjective.subsingleton

lemma cx_zero_iff : Subsingleton (A.cx.E i) ↔ A i = ⊥ := by
  change Subsingleton (A i) ↔ _
  constructor
  · intro _
    exact le_bot_iff.mp (fun x hx => congrArg Subtype.val
      (Subsingleton.elim (⟨x,hx⟩ : A i) 0))
  · intro h
    rw [h]
    infer_instance

lemma quot_zero_iff : Subsingleton (A.quot.E i) ↔ A i = ⊤ := by
  constructor
  · intro _
    exact top_unique (fun x _ => (A.π_eq_zero x).mp (Subsingleton.elim ..))
  · intro h
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := A.π_surjective x
    obtain ⟨y,rfl⟩ := A.π_surjective y
    simp [A.π_eq,h]

/-! ## Scalars -/

class Stable (A : X.Subcomplex) (R : Type*) [Ring R] [X.Scalar R] : Prop where
  smul_mem {i : ℤ} (r : R) {x : X.E i} : x ∈ A i → r • x ∈ A i

section
variable [X.Scalar R] [A.Stable R]

lemma smul_mem (r : R) {x : X.E i} (hx : x ∈ A i) : r • x ∈ A i := Stable.smul_mem r hx

variable (R) in
@[implicit_reducible] def submodule (i : ℤ) : Submodule R (X.E i) where
  __ := A i
  smul_mem' := A.smul_mem

@[simp] lemma mem_submodule (x : X.E i) : x ∈ A.submodule R i ↔ x ∈ A i := Iff.rfl

instance : A.cx.Scalar R where
  inst i := inferInstanceAs (Module R (A.submodule R i))
  d_smul _ _ _ := A.val_ext (d_smul ..)

instance : A.quot.Scalar R where
  inst i := QuotAb.module R (fun r _ hx => A.smul_mem r hx)
  d_smul h r x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (d_smul h r x)

@[simp] lemma val_smul (r : R) (x : A.cx.E i) : A.val (r • x) = r • A.val x := rfl
@[simp] lemma π_smul (r : R) (x : X.E i) : A.π.f i (r • x) = r • A.π.f i x := rfl

@[simp] lemma linear_ι : A.ι.Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π : A.π.Linear R := fun _ _ _ => rfl

lemma semilinear_lift [Y.Scalar S] {σ : S →+* R} {f : Y ⟶ₖ X} (hf : f.Semilinear σ) (h) :
    (A.lift f h).Semilinear σ := fun _ _ _ => A.val_ext (hf ..)

lemma semilinear_desc [Y.Scalar S] {σ : R →+* S} {f : X ⟶ₖ Y} (hf : f.Semilinear σ) (h) :
    (A.desc f h).Semilinear σ := by
  intro i r x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  exact hf i r x

lemma linear_lift [Y.Scalar R] {f : Y ⟶ₖ X} (hf : f.Linear R) (h) :
    (A.lift f h).Linear R := A.semilinear_lift hf.semi h

lemma linear_desc [Y.Scalar R] {f : X ⟶ₖ Y} (hf : f.Linear R) (h) :
    (A.desc f h).Linear R := A.semilinear_desc hf.semi h

variable [X.Scalar S] [A.Stable S]

instance [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_assoc ..)⟩

instance [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.quot.E i) where
  smul_assoc r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_assoc r s x)

instance [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_comm ..)⟩

instance [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.quot.E i) where
  smul_comm r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_comm r s x)

end

instance (priority := low) stable_int [inst : X.Scalar ℤ] : A.Stable ℤ := by
  rw [show inst = X.scalarInt from Subsingleton.elim ..]
  clear inst
  let := X.scalarInt
  exact ⟨fun n _ hx => (A _).zsmul_mem hx n⟩

section
attribute [local instance 1] scalarInt

end

section
variable [X.Scalar R]

instance : (⊤ : X.Subcomplex).Stable R := ⟨by simp⟩
instance : (⊥ : X.Subcomplex).Stable R := ⟨by simp⟩

instance (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊓ A').Stable R :=
  ⟨fun r _ hx => ⟨A.smul_mem r hx.1, A'.smul_mem r hx.2⟩⟩

instance (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊔ A').Stable R where
  smul_mem r := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.smul_mem r hx,_,A'.smul_mem r hy,(smul_add ..).symm⟩

instance {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨅ j, A j).Stable R where
  smul_mem r := by
    simp only [iInf_obj, AddSubgroup.mem_iInf]
    exact fun hx j => (A j).smul_mem r (hx j)

instance {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨆ j, A j).Stable R where
  smul_mem {i} r := by
    rw [iSup_obj]
    have h : (⨆ j, A j i) ≤ (⨆ j, A j i).comap ((X.smulMap r).f i) :=
      iSup_le fun j _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup (fun j => A j i) j) ((A j).smul_mem r hx)
    exact fun _ hx => h hx

end

/-! ## Images and preimages -/

def map (f : X ⟶ₖ Y) : Y.Subcomplex where
  obj i := (A i).map (f.f i)
  d_mem h := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, A.d_mem h hx, (f.comm h x).symm⟩

def comap (f : X ⟶ₖ Y) : X.Subcomplex where
  obj i := (B i).comap (f.f i)
  d_mem h := by
    intro x hx; rw [AddSubgroup.mem_comap, ← f.comm]
    exact B.d_mem h hx

@[simp] lemma mem_map (f : X ⟶ₖ Y) (y : Y.E i) :
    y ∈ A.map f i ↔ ∃ x ∈ A i, f.f i x = y := Iff.rfl

@[simp] lemma mem_comap (f : X ⟶ₖ Y) (x : X.E i) :
    x ∈ B.comap f i ↔ f.f i x ∈ B i := Iff.rfl

lemma map_le_iff_le_comap (f : X ⟶ₖ Y) : A.map f ≤ B ↔ A ≤ B.comap f :=
  forall_congr' fun _ => AddSubgroup.map_le_iff_le_comap

lemma stable_map [X.Scalar R] [Y.Scalar R] [A.Stable R] {f : X ⟶ₖ Y}
    (hf : f.Linear R) : (A.map f).Stable R where
  smul_mem r := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, A.smul_mem r hx, hf _ r x⟩

lemma stable_comap [X.Scalar R] [Y.Scalar S] [B.Stable S]
    {f : X ⟶ₖ Y} {σ : R →+* S} (hf : f.Semilinear σ) : (B.comap f).Stable R where
  smul_mem r := by
    intro x hx; rw [mem_comap, hf]; exact B.smul_mem _ hx

instance [X.Scalar R] [Y.Scalar R] [A.Stable R] (f : X ⟶ₖ Y) [hf : Fact (f.Linear R)] :
    (A.map f).Stable R := A.stable_map hf.out
instance [X.Scalar R] [Y.Scalar R] [B.Stable R] (f : X ⟶ₖ Y) [hf : Fact (f.Linear R)] :
    (B.comap f).Stable R := B.stable_comap hf.out.semi

end Subcomplex

/-! ## Kernel, range -/

namespace Hom

def ker (f : X ⟶ₖ Y) : X.Subcomplex := (⊥ : Y.Subcomplex).comap f

@[simp] lemma mem_ker (f : X ⟶ₖ Y) (x : X.E i) :
    x ∈ f.ker i ↔ f.f i x = 0 := Iff.rfl

def range (f : X ⟶ₖ Y) : Y.Subcomplex where
  obj i := (f.f i).range
  d_mem h := by rintro _ ⟨x,rfl⟩; exact ⟨_, (f.comm h x).symm⟩

@[simp] lemma mem_range (f : X ⟶ₖ Y) (y : Y.E i) :
    y ∈ f.range i ↔ ∃ x, f.f i x = y := Iff.rfl

lemma range_eq (f : X ⟶ₖ Y) : f.range = (⊤ : X.Subcomplex).map f := by ext; simp

lemma ker_eq_bot (f : X ⟶ₖ Y) : f.ker = ⊥ ↔ ∀ i, Injective (f.f i) := by
  rw [← le_bot_iff, Subcomplex.le_def]
  exact forall_congr' fun i => (injective_iff_map_eq_zero (f.f i)).symm

lemma range_eq_top (f : X ⟶ₖ Y) : f.range = ⊤ ↔ ∀ i, Surjective (f.f i) := by
  rw [← top_le_iff]
  exact ⟨fun h i _ => h i trivial, fun h i _ _ => h i _⟩

lemma Semilinear.stable_ker [X.Scalar R] [Y.Scalar S]
    {f : X ⟶ₖ Y} {σ : R →+* S} (hf : f.Semilinear σ) : f.ker.Stable R :=
  Subcomplex.stable_comap _ hf

instance [X.Scalar R] [Y.Scalar R] (f : X ⟶ₖ Y) [hf : Fact (f.Linear R)] :
    f.ker.Stable R := hf.out.semi.stable_ker

instance [X.Scalar R] [Y.Scalar R] (f : X ⟶ₖ Y) [Fact (f.Linear R)] :
    f.range.Stable R := by rw [range_eq]; infer_instance

variable (f : X ⟶ₖ Y)

@[simp] lemma f_val_ker (x : f.ker.cx.E i) : f.f i (f.ker.val x) = 0 := x.2

@[simp] lemma comp_ker : f.comp f.ker.ι = 0 := by ext; simp

lemma exact_ker (i : ℤ) : Exact (f.ker.ι.f i) (f.f i) := fun x => f.ker.mem_iff x

lemma exact_range (i : ℤ) : Exact (f.f i) (f.range.π.f i) := fun y => f.range.π_eq_zero y

lemma shortExact_ker (hf : ∀ i, Surjective (f.f i)) : ShortExact f.ker.ι f :=
  ⟨fun _ => f.ker.val_injective, f.exact_ker, hf⟩

lemma shortExact_range (hf : ∀ i, Injective (f.f i)) : ShortExact f f.range.π :=
  ⟨hf, f.exact_range, fun _ => f.range.π_surjective⟩

def toFiber : f.ker.cx ⟶ₖ fiber f :=
  fiber.lift f.ker.ι (Homotopy.ofEq f.comp_ker)

@[simp] lemma toFiber_f_apply (x : f.ker.cx.E i) :
    f.toFiber.f i x = fiber.mk (f.ker.val x) 0 := rfl

lemma qiso_toFiber (hf : ∀ i, Surjective (f.f i)) : f.toFiber.Qiso :=
  (f.shortExact_ker hf).qiso_toFiber

@[simp] lemma linear_toFiber [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] :
    f.toFiber.Linear R := by intro i r x; ext <;> simp

/-! ## Restriction and descent -/

def MapsTo (f : X ⟶ₖ Y) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∀ ⦃i⦄ ⦃x⦄, x ∈ A i → f.f i x ∈ B i

lemma mapsTo_iff_le_comap : f.MapsTo A B ↔ A ≤ B.comap f := Iff.rfl
lemma mapsTo_iff_map_le : f.MapsTo A B ↔ A.map f ≤ B :=
  (A.map_le_iff_le_comap B f).symm

variable {A B}

def restrict (m : f.MapsTo A B) : A.cx ⟶ₖ B.cx :=
  B.lift (f.comp A.ι) (fun _ x => m (A.val_mem x))

def mapQuot (m : f.MapsTo A B) : A.quot ⟶ₖ B.quot :=
  A.desc (B.π.comp f) (fun _ _ hx => (B.π_eq_zero _).mpr (m hx))

@[simp] lemma val_restrict (m : f.MapsTo A B) (x : A.cx.E i) :
    B.val ((f.restrict m).f i x) = f.f i (A.val x) := rfl

@[simp] lemma mapQuot_π_apply (m : f.MapsTo A B) (x : X.E i) :
    (f.mapQuot m).f i (A.π.f i x) = B.π.f i (f.f i x) := rfl

@[simp] lemma ι_restrict (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

variable {f}

lemma MapsTo.comp {C : Z.Subcomplex} {g : Y ⟶ₖ Z} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.comp f).MapsTo A C := fun _ _ hx => n (m hx)

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

lemma restrict_comp {C : Z.Subcomplex} {g : Y ⟶ₖ Z} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp {C : Z.Subcomplex} {g : Y ⟶ₖ Z} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  A.π_cancel (by rw [comp_assoc, mapQuot_π, mapQuot_π, ← comp_assoc, mapQuot_π, comp_assoc])

@[simp] lemma restrict_id :
    (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id :
    (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  A.π_cancel (by simp)

variable [X.Scalar R] [A.Stable R]

section
variable [Y.Scalar S] [B.Stable S] {σ : R →+* S}

lemma Semilinear.restrict (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.restrict m).Semilinear σ :=
  fun _ _ _ => B.val_ext (hf ..)

lemma Semilinear.mapQuot (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.mapQuot m).Semilinear σ := by
  intro i r x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  rw [← A.π_smul, mapQuot_π_apply, mapQuot_π_apply, hf, B.π_smul]

end

variable [Y.Scalar R] [B.Stable R]

lemma Linear.restrict (hf : f.Linear R) (m : f.MapsTo A B) :
    (f.restrict m).Linear R := hf.semi.restrict m

lemma Linear.mapQuot (hf : f.Linear R) (m : f.MapsTo A B) :
    (f.mapQuot m).Linear R := hf.semi.mapQuot m

end Hom

namespace Subcomplex

variable {A} {A' A'' : X.Subcomplex}

def inclusion (h : A ≤ A') : A.cx ⟶ₖ A'.cx :=
  (Hom.id _).restrict (Hom.mapsTo_id.mpr h)

def projection (h : A ≤ A') : A.quot ⟶ₖ A'.quot :=
  (Hom.id _).mapQuot (Hom.mapsTo_id.mpr h)

@[simp] lemma val_inclusion (h : A ≤ A') (x : A.cx.E i) :
    A'.val ((inclusion h).f i x) = A.val x := rfl

@[simp] lemma ι_inclusion (h : A ≤ A') : A'.ι.comp (inclusion h) = A.ι := rfl

@[simp] lemma inclusion_refl : inclusion (le_refl A) = Hom.id _ := rfl

@[simp] lemma inclusion_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (inclusion h').comp (inclusion h) = inclusion (h.trans h') := rfl

lemma inclusion_injective (h : A ≤ A') : Injective ((inclusion h).f i) :=
  fun _ _ e => A.val_ext (congrArg A'.val e)

@[simp] lemma projection_π_apply (h : A ≤ A') (x : X.E i) :
    (projection h).f i (A.π.f i x) = A'.π.f i x := rfl

@[simp] lemma projection_π (h : A ≤ A') : (projection h).comp A.π = A'.π := rfl

@[simp] lemma projection_refl : projection (le_refl A) = Hom.id _ := Hom.mapQuot_id

@[simp] lemma projection_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (projection h').comp (projection h) = projection (h.trans h') :=
  A.π_cancel (by simp [Hom.comp_assoc])

lemma projection_surjective (h : A ≤ A') : Surjective ((projection h).f i) := by
  intro x
  obtain ⟨x,rfl⟩ := A'.π_surjective x
  exact ⟨_, projection_π_apply h x⟩

variable [X.Scalar R] [A.Stable R] [A'.Stable R]

@[simp] lemma linear_inclusion (h : A ≤ A') : (inclusion h).Linear R :=
  Hom.linear_id.restrict _

@[simp] lemma linear_projection (h : A ≤ A') : (projection h).Linear R :=
  Hom.linear_id.mapQuot _

end Subcomplex

namespace Pairing

def MapsTo (p : Pairing X Y Z) (A : X.Subcomplex) (B : Y.Subcomplex) (C : Z.Subcomplex) :
    Prop :=
  ∀ ⦃i j k⦄ (h : i+j=k) ⦃x y⦄, x ∈ A i → y ∈ B j → p.f h x y ∈ C k

variable (p : Pairing X Y Z) {A B} {C : Z.Subcomplex}

lemma MapsTo.flip {p : Pairing X Y Z} (m : p.MapsTo A B C) : p.flip.MapsTo B A C :=
  fun _ _ _ _ _ _ hy hx => (C _).zsmul_mem (m _ hx hy) _

def codRestrict (C : Z.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x y, p.f h x y ∈ C k) :
    Pairing X Y C.cx where
  f h := biAdd (fun x y => C.sub _ (m h x y))
    (by intros; ext; simp) (by intros; ext; simp)
  leibniz h hi hj hk x y := C.val_ext (p.leibniz h hi hj hk x y)

@[simp] lemma val_codRestrict (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    C.val ((p.codRestrict C m).f h x y) = p.f h x y := rfl

def restrict (m : p.MapsTo A B C) : Pairing A.cx B.cx C.cx :=
  (p.pre A.ι B.ι).codRestrict C (fun _ _ _ h x y => m h (A.val_mem x) (B.val_mem y))

@[simp] lemma val_restrict (m : p.MapsTo A B C) (h : i+j=k)
    (x : A.cx.E i) (y : B.cx.E j) :
    C.val ((p.restrict m).f h x y) = p.f h (A.val x) (B.val y) := rfl

lemma maps_restrict (m : p.MapsTo A B C) :
    (p.restrict m).Maps p A.ι B.ι C.ι := by intro i j k h x y; rfl

def descLeft (A : X.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k), ∀ x ∈ A i, ∀ y, p.f h x y = 0) :
    Pairing A.quot Y Z where
  f h := QuotAb.lift (p.f h) (fun x hx => AddMonoidHom.ext (m h x hx))
  leibniz h hi hj hk x y := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact p.leibniz h hi hj hk x y

@[simp] lemma descLeft_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descLeft A m).f h (A.π.f i x) y = p.f h x y := rfl

def descRight (B : Y.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x, ∀ y ∈ B j, p.f h x y = 0) :
    Pairing X B.quot Z where
  f h := (QuotAb.lift (p.f h).flip (fun y hy => AddMonoidHom.ext fun x => m h x y hy)).flip
  leibniz h hi hj hk x y := by
    obtain ⟨y,rfl⟩ := B.π_surjective y
    exact p.leibniz h hi hj hk x y

@[simp] lemma descRight_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descRight B m).f h x (B.π.f j y) = p.f h x y := rfl

def mapQuot (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    Pairing A.quot B.quot C.quot :=
  ((p.post C.π).descLeft A (fun _ _ _ h _ hx _ => (C.π_eq_zero _).mpr (l h hx trivial))).descRight
    B (by
      intro i j k h x y hy
      obtain ⟨x,rfl⟩ := A.π_surjective x
      exact (C.π_eq_zero _).mpr (r h trivial hy))

@[simp] lemma mapQuot_π (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C)
    (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.mapQuot l r).f h (A.π.f i x) (B.π.f j y) = C.π.f k (p.f h x y) := rfl

lemma maps_mapQuot (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    p.Maps (p.mapQuot l r) A.π B.π C.π := by intro i j k h x y; rfl

variable {p} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma Bilinear.codRestrict [C.Stable R] (hp : p.Bilinear R) (m) :
    (p.codRestrict C m).Bilinear R := by
  constructor
  · intro i j k e r x y; exact C.val_ext (hp.left e r x y)
  · intro i j k e r x y; exact C.val_ext (hp.right e r x y)

lemma Bilinear.descLeft [A.Stable R] (hp : p.Bilinear R) (m) :
    (p.descLeft A m).Bilinear R := by
  constructor <;> intro i j k e r x y <;> obtain ⟨x,rfl⟩ := A.π_surjective x
  · exact hp.left e r x y
  · exact hp.right e r x y

lemma Bilinear.descRight [B.Stable R] (hp : p.Bilinear R) (m) :
    (p.descRight B m).Bilinear R := by
  constructor <;> intro i j k e r x y <;> obtain ⟨y,rfl⟩ := B.π_surjective y
  · exact hp.left e r x y
  · exact hp.right e r x y

variable [A.Stable R] [B.Stable R] [C.Stable R]

lemma Bilinear.restrict (hp : p.Bilinear R) (m : p.MapsTo A B C) :
    (p.restrict m).Bilinear R :=
  (hp.pre A.linear_ι B.linear_ι).codRestrict _

lemma Bilinear.mapQuot (hp : p.Bilinear R) (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    (p.mapQuot l r).Bilinear R :=
  ((hp.post C.linear_π).descLeft _).descRight _

end Pairing
end OAI.NumberTheory.Transcendence.Cx
