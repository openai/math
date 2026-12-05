module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

namespace OAI

/-! Rational cochain complexes.

`p n` are pairwise orthogonal projectors. Their images form a cochain
complex in the usual sense. They need not jointly span, nor jointly
separate points. We care chiefly about the homogeneous parts; packaging
all degrees in a single type lets us do linear algebra unencumbered
by indices.

`cl` and `r`: projection onto total cohomology and representative,
as linear maps. `cl` is arbitrarily extended from cocycles to all cochains.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier

universe u v w

public structure RationalComplex where
  carrier : Type u
  [addC : AddCommGroup carrier]
  [modC : Module ℚ carrier]
  p : ℤ → carrier →ₗ[ℚ] carrier
  d : carrier →ₗ[ℚ] carrier
  project_comp (m n : ℤ) (x : carrier) : p m (p n x) = if m = n then p m x else 0
  d_comp_d (x : carrier) : d (d x) = 0
  d_project (n : ℤ) (x : carrier) : d (p n x) = p (n+1) (d x)

namespace RationalComplex

variable (X : RationalComplex)

public section
attribute [instance] RationalComplex.addC RationalComplex.modC

instance : CoeSort RationalComplex.{u} (Type u) := ⟨RationalComplex.carrier⟩

attribute [simp] RationalComplex.d_comp_d

@[simp] theorem pp_eq (n : ℤ) (x : X) : X.p n (X.p n x) = X.p n x := by
  rw [X.project_comp, ite_eq_left rfl]

end

public structure CohomologyModel (X : RationalComplex.{u}) where
  T : Type u
  [add : AddCommGroup T]
  [mod : Module ℚ T]
  cl : X →ₗ[ℚ] T
  representative : T →ₗ[ℚ] X
  closed_rep (a : T) : X.d (representative a) = 0
  class_rep (a : T) : cl (representative a) = a
  ker (x : X) (hx : X.d x = 0) : cl x = 0 ↔ ∃ z, X.d z = x

public opaque representation (X : RationalComplex.{u}) : CohomologyModel X := by
  let W := LinearMap.ker X.d
  let N := Submodule.comap W.subtype (LinearMap.range X.d)
  let a := N.mkQ.exists_extend
  let b := N.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  apply Classical.choice
  obtain ⟨cl, hcl⟩ := a
  obtain ⟨r, hr⟩ := b
  refine ⟨⟨_, cl, W.subtype ∘ₗ r, fun y => (r y).property, fun y =>
    (LinearMap.congr_fun hcl (r y)).trans (LinearMap.congr_fun hr y), ?_⟩⟩
  intro x hx
  have e : cl x = N.mkQ ⟨x,hx⟩ := LinearMap.congr_fun hcl ⟨x,hx⟩
  rw [e]
  exact Submodule.Quotient.mk_eq_zero N

@[expose] public section

/-- Total cohomology. -/
@[implicit_reducible] def H := X.representation.T

instance : AddCommGroup X.H := X.representation.add
instance : Module ℚ X.H := X.representation.mod

def cl : X →ₗ[ℚ] X.H := X.representation.cl
def representative : X.H →ₗ[ℚ] X := X.representation.representative

@[simp] theorem dr (a : X.H) : X.d (X.representative a) = 0 := X.representation.closed_rep a
@[simp] theorem clr (a : X.H) : X.cl (X.representative a) = a := X.representation.class_rep a

theorem cl_zero {x : X} (hx : X.d x = 0) : X.cl x = 0 ↔ ∃ z, X.d z = x :=
  X.representation.ker x hx

@[simp] theorem cl_d (x : X) : X.cl (X.d x) = 0 :=
  (X.cl_zero (X.d_comp_d _)).2 ⟨_,rfl⟩

theorem cl_eq {x y : X} (hx : X.d x = 0) (hy : X.d y = 0) :
    X.cl x = X.cl y ↔ ∃ z, X.d z = x - y := by
  rw [← sub_eq_zero, ← map_sub, X.cl_zero (by simp [hx,hy])]

theorem rcl {x : X} (hx : X.d x = 0) : ∃ z, X.d z = X.representative (X.cl x) - x :=
  (X.cl_eq (X.dr _) hx).mp (X.clr _)

theorem rcl_map {E : Type*} [AddCommGroup E] [Module ℚ E] (f : X →ₗ[ℚ] E)
    (hf : ∀ x, f (X.d x) = 0) {x : X} (hx : X.d x = 0) :
    f (X.representative (X.cl x)) = f x := by
  obtain ⟨z,hz⟩ := X.rcl hx
  rw [← sub_eq_zero, ← map_sub, ← hz, hf]

theorem cl_surjective (a : X.H) : ∃ x, X.d x = 0 ∧ X.cl x = a :=
  ⟨_, X.dr a, X.clr a⟩

@[elab_as_elim]
theorem induction {motive : X.H → Prop} (a : X.H)
    (of_cl : ∀ x, X.d x = 0 → motive (X.cl x)) : motive a := by
  obtain ⟨x,hx,rfl⟩ := X.cl_surjective a
  exact of_cl x hx

theorem pd (n : ℤ) (x : X) : X.p n (X.d x) = X.d (X.p (n-1) x) := by
  rw [X.d_project, sub_add_cancel]

def π (n : ℤ) : X.H →ₗ[ℚ] X.H := X.cl ∘ₗ X.p n ∘ₗ X.representative

theorem π_cl (n : ℤ) {x : X} (hx : X.d x = 0) :
    X.π n (X.cl x) = X.cl (X.p n x) :=
  X.rcl_map (X.cl ∘ₗ X.p n) (by simp [X.pd]) hx

theorem ππ (m n : ℤ) (a : X.H) :
    X.π m (X.π n a) = if m = n then X.π m a else 0 := by
  induction a using X.induction with | of_cl x hx =>
  rw [X.π_cl n hx, X.π_cl _ (by rw [X.d_project, hx, map_zero]), X.project_comp, X.π_cl m hx]
  split
  · rfl
  · exact map_zero _

@[simp] theorem ππ_eq (n : ℤ) (a : X.H) : X.π n (X.π n a) = X.π n a := by
  rw [X.ππ, ite_eq_left rfl]

/-- Homogeneous cochain. -/
def HasDegree (n : ℤ) (x : X) : Prop := X.p n x = x

/-- Homogeneous cohomology class. -/
def ClassHasDegree (n : ℤ) (a : X.H) : Prop := X.π n a = a

@[simp] theorem hasDegree_p (n : ℤ) (x : X) : X.HasDegree n (X.p n x) := X.pp_eq ..
@[simp] theorem classHasDegree_π (n : ℤ) (a : X.H) : X.ClassHasDegree n (X.π n a) := X.ππ_eq ..

@[simp] theorem hasDegree_zero (n : ℤ) : X.HasDegree n 0 := map_zero _
@[simp] theorem classHasDegree_zero (n : ℤ) : X.ClassHasDegree n 0 := map_zero _

variable {X} {n : ℤ}

theorem HasDegree.eq {x : X} (h : X.HasDegree n x) : X.p n x = x := h

theorem HasDegree.add {x y : X} (hx : X.HasDegree n x) (hy : X.HasDegree n y) :
    X.HasDegree n (x+y) := by rw [HasDegree, map_add, hx.eq, hy.eq]

theorem HasDegree.sub {x y : X} (hx : X.HasDegree n x) (hy : X.HasDegree n y) :
    X.HasDegree n (x-y) := by rw [HasDegree, map_sub, hx.eq, hy.eq]

theorem HasDegree.neg {x : X} (hx : X.HasDegree n x) : X.HasDegree n
    (-x) := by rw [HasDegree, map_neg, hx.eq]

theorem HasDegree.smul {x : X} (hx : X.HasDegree n x) (c : ℚ) : X.HasDegree n (c • x) := by
  rw [HasDegree, map_smul, hx.eq]

theorem ClassHasDegree.eq {x : X.H} (h : X.ClassHasDegree n x) : X.π n x = x := h

theorem ClassHasDegree.add {x y : X.H} (hx : X.ClassHasDegree n x) (hy : X.ClassHasDegree n y) :
    X.ClassHasDegree n (x+y) := by rw [ClassHasDegree, map_add, hx.eq, hy.eq]

theorem ClassHasDegree.sub {x y : X.H} (hx : X.ClassHasDegree n x) (hy : X.ClassHasDegree n y) :
    X.ClassHasDegree n (x-y) := by rw [ClassHasDegree, map_sub, hx.eq, hy.eq]

theorem ClassHasDegree.neg {x : X.H} (hx : X.ClassHasDegree n x) : X.ClassHasDegree n
    (-x) := by rw [ClassHasDegree, map_neg, hx.eq]

theorem ClassHasDegree.smul {x : X.H} (hx : X.ClassHasDegree n x) (c : ℚ) : X.ClassHasDegree n
    (c • x) := by
  rw [ClassHasDegree, map_smul, hx.eq]

theorem HasDegree.d {x : X} (hx : X.HasDegree n x) : X.HasDegree (n+1)
    (X.d x) := by rw [HasDegree, ← X.d_project, hx.eq]

theorem HasDegree.cl {x : X} (h : X.HasDegree n x) (hx : X.d x = 0) : X.ClassHasDegree n
    (X.cl x) := by
  rw [ClassHasDegree, X.π_cl n hx, h.eq]

theorem ClassHasDegree.rep {a : X.H} (ha : X.ClassHasDegree n a) :
    ∃ x, X.HasDegree n x ∧ X.d x = 0 ∧ X.cl x = a :=
  ⟨_, X.hasDegree_p n (X.representative a), by rw [X.d_project, X.dr, map_zero], ha⟩

theorem HasDegree.primitive {x : X} (h : X.HasDegree n x) (hx : X.d x = 0) (h0 : X.cl x = 0) :
    ∃ z, X.HasDegree (n-1) z ∧ X.d z = x := by
  obtain ⟨z,hz⟩ := (X.cl_zero hx).mp h0
  exact ⟨_, X.hasDegree_p (n-1) z, by rw [← X.pd, hz, h.eq]⟩

variable (X)

/-- Vanishing of cohomology in degree `n`. -/
def Vanishes (n : ℤ) : Prop := ∀ a, X.ClassHasDegree n a → a = 0

theorem vanishes_iff : X.Vanishes n ↔ ∀ x, X.HasDegree n x → X.d x = 0 → X.cl x = 0 := by
  constructor
  · intro h x hx hd
    exact h _ (hx.cl hd)
  · intro h a ha
    obtain ⟨x,hx,hd,rfl⟩ := ha.rep
    exact h x hx hd

/-- Cohomology bounded below. -/
def BoundedBelow : Prop := ∃ n : ℤ, ∀ i < n, X.Vanishes i

/-- Degree-preserving cochain map. -/
structure Hom (Y : RationalComplex) where
  f : X →ₗ[ℚ] Y
  d (x : X) : Y.d (f x) = f (X.d x)
  p (n : ℤ) (x : X) : Y.p n (f x) = f (X.p n x)

namespace Hom

variable {X} {Y : RationalComplex} {T : RationalComplex}

instance : CoeFun (X.Hom Y) (fun _ => X → Y) := ⟨fun f => f.f⟩

theorem ext (f g : X.Hom Y) (e : ∀ x, f x = g x) : f = g := by
  have l : f.f = g.f := LinearMap.ext e
  cases f; cases g; cases l; rfl

variable (f : X.Hom Y)

def onCohomology : X.H →ₗ[ℚ] Y.H := Y.cl ∘ₗ f.f ∘ₗ X.representative

theorem h_cl {x : X} (hx : X.d x = 0) : f.onCohomology (X.cl x) = Y.cl (f x) :=
  X.rcl_map (Y.cl ∘ₗ f.f) (by simp [← f.d]) hx

theorem dx {x : X} (hx : X.d x = 0) : Y.d (f x) = 0 := by rw [f.d, hx, map_zero]

theorem π (n : ℤ) (a : X.H) : Y.π n (f.onCohomology a) = f.onCohomology (X.π n a) := by
  obtain ⟨x,hx,rfl⟩ := X.cl_surjective a
  rw [f.h_cl hx, X.π_cl n hx, Y.π_cl n (f.dx hx),
    f.h_cl (by rw [X.d_project, hx, map_zero]), f.p]

theorem maps_hasDegree {x : X} (hx : X.HasDegree n x) : Y.HasDegree n (f x) := by
  rw [HasDegree, f.p, hx.eq]

theorem maps_classHasDegree {a : X.H} (ha : X.ClassHasDegree n a) : Y.ClassHasDegree n
    (f.onCohomology a) := by
  rw [ClassHasDegree, f.π, ha.eq]

def id (X : RationalComplex) : X.Hom X where
  f := LinearMap.id
  d _ := rfl
  p _ _ := rfl

@[simp] theorem id_apply (x : X) : id X x = x := rfl

@[simp] theorem id_h (a : X.H) : (id X).onCohomology a = a := X.clr _

def comp (g : Y.Hom T) (f : X.Hom Y) : X.Hom T where
  f := g.f ∘ₗ f.f
  d x := by simp [g.d,f.d]
  p n x := by simp [g.p,f.p]

@[simp] theorem comp_apply (g : Y.Hom T) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_h (g : Y.Hom T) (a : X.H) :
    (g.comp f).onCohomology a = g.onCohomology (f.onCohomology a) :=
  (g.h_cl (f.dx (X.dr a))).symm

instance : Zero (X.Hom Y) := ⟨⟨0, by simp, by simp⟩⟩

@[simp] theorem zero_apply (x : X) : (0 : X.Hom Y) x = 0 := rfl

@[simp] theorem zero_h (a : X.H) : (0 : X.Hom Y).onCohomology a = 0 := map_zero Y.cl

def InjectiveAt (n : ℤ) : Prop := ∀ a, X.ClassHasDegree n a → f.onCohomology a = 0 → a = 0

def SurjectiveAt (n : ℤ) : Prop :=
    ∀ b, Y.ClassHasDegree n b → ∃ a, X.ClassHasDegree n a ∧ f.onCohomology a = b

/-- Isomorphism on cohomology in every degree. -/
def QuasiIso : Prop := ∀ n, f.InjectiveAt n ∧ f.SurjectiveAt n

variable {f}

theorem InjectiveAt.eq {a b : X.H} (h : f.InjectiveAt n) (ha : X.ClassHasDegree n a)
    (hb : X.ClassHasDegree n b)
    (e : f.onCohomology a = f.onCohomology b) : a = b :=
  sub_eq_zero.mp (h _ (ha.sub hb) (by rw [map_sub, e, sub_self]))

theorem surjective_of_exists (h : ∀ b, Y.ClassHasDegree n b → ∃ a, f.onCohomology a = b) :
    f.SurjectiveAt n := by
  intro b hb
  obtain ⟨a,rfl⟩ := h b hb
  exact ⟨_, X.classHasDegree_π n a, (f.π _ _).symm.trans hb⟩

theorem QuasiIso.inj (h : f.QuasiIso) (n : ℤ) : f.InjectiveAt n := (h n).1

theorem QuasiIso.surj (h : f.QuasiIso) (n : ℤ) : f.SurjectiveAt n := (h n).2

theorem iso_of_bijective (h : Function.Bijective f.onCohomology) : f.QuasiIso := fun _ =>
  ⟨fun _ _ ha => h.1 (ha.trans (map_zero _).symm),
    surjective_of_exists (fun b _ => h.2 b)⟩

theorem iso_id (X : RationalComplex) : (id X).QuasiIso :=
  fun _ => ⟨fun a _ ha => ((id_h a).symm.trans ha),
    fun _ hb => ⟨_, hb, id_h _⟩⟩

variable {g : Y.Hom T}

theorem InjectiveAt.comp (hg : g.InjectiveAt n) (hf : f.InjectiveAt n) : (g.comp f).InjectiveAt n :=
  fun _ ha e => hf _ ha (hg _ (f.maps_classHasDegree ha) (by simpa using e))

theorem SurjectiveAt.comp (hg : g.SurjectiveAt n) (hf : f.SurjectiveAt n) :
    (g.comp f).SurjectiveAt n := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := hg _ hc
  obtain ⟨a,ha,rfl⟩ := hf _ hb
  exact ⟨a,ha,comp_h ..⟩

theorem InjectiveAt.of_comp (h : (g.comp f).InjectiveAt n) : f.InjectiveAt n :=
  fun _ ha e => h _ ha (by rw [comp_h, e, map_zero])

theorem SurjectiveAt.of_comp (h : (g.comp f).SurjectiveAt n) : g.SurjectiveAt n := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := h _ hc
  exact ⟨_,f.maps_classHasDegree ha,(comp_h ..).symm⟩

theorem SurjectiveAt.cancel (h : (g.comp f).SurjectiveAt n) (hg : g.InjectiveAt n) :
    f.SurjectiveAt n := by
  intro b hb
  obtain ⟨a,ha,e⟩ := h _ (g.maps_classHasDegree hb)
  exact ⟨_,ha,hg.eq (f.maps_classHasDegree ha) hb (by simpa using e)⟩

theorem InjectiveAt.cancel (h : (g.comp f).InjectiveAt n) (hf : f.SurjectiveAt n) :
    g.InjectiveAt n := by
  intro b hb e
  obtain ⟨a,ha,rfl⟩ := hf _ hb
  rw [h _ ha (by simpa), map_zero]

theorem QuasiIso.comp (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso :=
  fun i => ⟨(hg i).1.comp (hf i).1, (hg i).2.comp (hf i).2⟩

theorem QuasiIso.left (h : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso :=
  fun i => ⟨(h i).1.cancel (hf i).2, (h i).2.of_comp⟩

theorem QuasiIso.right (h : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso :=
  fun i => ⟨(h i).1.of_comp, (h i).2.cancel (hg i).1⟩

theorem injective_iff : f.InjectiveAt n ↔
    ∀ x, X.HasDegree n x → X.d x = 0 → Y.cl (f x) = 0 → X.cl x = 0 := by
  constructor
  · intro h x hx hd e
    exact h _ (hx.cl hd) ((f.h_cl hd).trans e)
  · intro h a ha e
    obtain ⟨x,hx,hd,rfl⟩ := ha.rep
    exact h x hx hd ((f.h_cl hd).symm.trans e)

theorem surjective_iff : f.SurjectiveAt n ↔
    ∀ y, Y.HasDegree n y → Y.d y = 0 →
      ∃ x, X.HasDegree n x ∧ X.d x = 0 ∧ Y.cl (f x) = Y.cl y := by
  constructor
  · intro h y hy hd
    obtain ⟨a,ha,e⟩ := h _ (hy.cl hd)
    obtain ⟨x,hx,hx',rfl⟩ := ha.rep
    exact ⟨x,hx,hx',(f.h_cl hx').symm.trans e⟩
  · intro h b hb
    obtain ⟨y,hy,hd,rfl⟩ := hb.rep
    obtain ⟨x,hx,hx',e⟩ := h y hy hd
    exact ⟨_,hx.cl hx',(f.h_cl hx').trans e⟩

end Hom

end

end RationalComplex
end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
