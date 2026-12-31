module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Atoms
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Bundled smooth representations

Smooth complex representations of a group with topology; intended for locally
profinite groups. No topology on the module is required. Here "smooth" as usual
means locally constant on vectors. All carriers here are small (`Type`), so the
space of representations (and of isomorphism classes) lives in `Type 1`.

Hom, Iso, Sub are bundled separately (rather than abbreviations of structures on
`Representation`) so that one can infer the bundled operand(s) unambiguously from
the type, e.g. for functoriality. One can always use Mathlib's API via `π.ρ`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A smooth representation. -/
structure SmRep (G : Type) [Group G] [TopologicalSpace G] where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  ρ : Representation ℂ G V
  smooth (v : V) : ∀ᶠ g in 𝓝 1, ρ g v = v

namespace SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

attribute [instance] add SmRep.module

instance : CoeSort (SmRep G) Type := ⟨V⟩

attribute [coe] V

lemma ρ_one (π : SmRep G) (x : π) : π.ρ 1 x = x := by simp

lemma ρ_mul (π : SmRep G) (g h : G) (x : π) : π.ρ (g * h) x = π.ρ g (π.ρ h x) := by simp

/-- Intertwining map. -/
structure Hom (π σ : SmRep G) extends π →ₗ[ℂ] σ where
  comm' (g : G) (x : π) : toLinearMap (π.ρ g x) = σ.ρ g (toLinearMap x)

variable {π σ τ : SmRep G}

namespace Hom

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : Hom π σ → (π →ₗ[ℂ] σ)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : FunLike (Hom π σ) π σ where
  coe f := f.toLinearMap
  coe_injective := DFunLike.coe_injective.comp toLinearMap_injective

instance : LinearMapClass (Hom π σ) ℂ π σ where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[simp] lemma coe_toLinearMap (f : Hom π σ) : ⇑f.toLinearMap = f := rfl

@[simp] lemma coe_mk (f : π →ₗ[ℂ] σ) (h) : ⇑(mk f h : Hom π σ) = f := rfl

@[ext]
lemma ext {f g : Hom π σ} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

lemma comm (f : Hom π σ) (g : G) (x : π) : f (π.ρ g x) = σ.ρ g (f x) := f.comm' g x

def id (π : SmRep G) : Hom π π := ⟨LinearMap.id, fun _ _ => rfl⟩

@[simp] lemma id_apply (x : π) : id π x = x := rfl

def comp (f : Hom σ τ) (g : Hom π σ) : Hom π τ :=
  ⟨f.toLinearMap.comp g.toLinearMap, by intro h x; change f (g _) = _; rw [g.comm, f.comm]; rfl⟩

@[simp] lemma comp_apply (f : Hom σ τ) (g : Hom π σ) (x : π) :
    f.comp g x = f (g x) := rfl

end Hom

/-- Intertwining isomorphism. -/
structure Iso (π σ : SmRep G) extends π ≃ₗ[ℂ] σ where
  comm' (g : G) (x : π) : toLinearEquiv (π.ρ g x) = σ.ρ g (toLinearEquiv x)

namespace Iso

lemma toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : Iso π σ → (π ≃ₗ[ℂ] σ)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : EquivLike (Iso π σ) π σ where
  coe f := f.toLinearEquiv
  inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv
  right_inv f := f.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (DFunLike.coe_injective h)

instance : LinearEquivClass (Iso π σ) ℂ π σ where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[simp] lemma coe_toLinearEquiv (e : Iso π σ) : ⇑e.toLinearEquiv = e := rfl

@[simp] lemma coe_mk (e : π ≃ₗ[ℂ] σ) (h) : ⇑(mk e h : Iso π σ) = e := rfl

@[ext] lemma ext {e e' : Iso π σ} (h : ∀ x, e x = e' x) : e = e' := DFunLike.ext _ _ h

lemma comm (e : Iso π σ) (g : G) (x : π) : e (π.ρ g x) = σ.ρ g (e x) := e.comm' g x

def toHom (e : Iso π σ) : Hom π σ := ⟨e.toLinearMap, e.comm⟩

@[simp] lemma coe_toHom (e : Iso π σ) : ⇑e.toHom = e := rfl

def refl (π : SmRep G) : Iso π π := ⟨.refl ℂ π, fun _ _ => rfl⟩

@[simp] lemma refl_apply (x : π) : refl π x = x := rfl

def symm (e : Iso π σ) : Iso σ π :=
  ⟨e.toLinearEquiv.symm, fun g x => by
    apply e.toLinearEquiv.injective
    rw [e.comm', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩

def trans (e : Iso π σ) (e' : Iso σ τ) : Iso π τ :=
  ⟨e.toLinearEquiv.trans e'.toLinearEquiv, by
    intro h x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e.comm', e'.comm']⟩

@[simp] lemma trans_apply (e : Iso π σ) (e' : Iso σ τ) (x : π) :
    e.trans e' x = e' (e x) := rfl

@[simp] lemma apply_symm_apply (e : Iso π σ) (x : σ) : e (e.symm x) = x := e.right_inv x

@[simp] lemma symm_apply_apply (e : Iso π σ) (x : π) : e.symm (e x) = x := e.left_inv x

@[simp] lemma symm_symm (e : Iso π σ) : e.symm.symm = e := rfl

lemma bijective (e : Iso π σ) : Function.Bijective e := e.toLinearEquiv.bijective
lemma surjective (e : Iso π σ) : Function.Surjective e := e.bijective.2
lemma injective (e : Iso π σ) : Function.Injective e := e.bijective.1

end Iso

def Hom.ofBijective (f : Hom π σ) (hf : Function.Bijective f) : Iso π σ :=
  ⟨.ofBijective f.toLinearMap hf, f.comm⟩

def IsIso (π σ : SmRep G) : Prop := Nonempty (π.Iso σ)

@[refl] lemma IsIso.refl (π : SmRep G) : π.IsIso π := ⟨.refl π⟩
lemma IsIso.symm (h : π.IsIso σ) : σ.IsIso π := by obtain ⟨e⟩ := h; exact ⟨e.symm⟩
lemma IsIso.trans (h : π.IsIso σ) (h' : σ.IsIso τ) : π.IsIso τ := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨e.trans e'⟩

lemma Iso.isIso (e : Iso π σ) : π.IsIso σ := ⟨e⟩

instance : Setoid (SmRep G) :=
  ⟨IsIso, IsIso.refl, IsIso.symm, IsIso.trans⟩

/-- Short exact sequence predicate. -/
structure SES (f : Hom π σ) (g : Hom σ τ) : Prop where
  injective : Function.Injective f
  exact (y : σ) : g y = 0 ↔ ∃ x, f x = y
  surjective : Function.Surjective g

/-- Subrepresentation. The associated representation is `π.sub S`,
with carrier `S.toSubmodule`. -/
structure Sub (π : SmRep G) where
  toSubmodule : Submodule ℂ π
  stable (g : G) {x : π} : x ∈ toSubmodule → π.ρ g x ∈ toSubmodule

namespace Sub

lemma toSubmodule_injective :
    Function.Injective (toSubmodule : π.Sub → Submodule ℂ π) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : SetLike π.Sub π where
  coe S := S.toSubmodule
  coe_injective := SetLike.coe_injective.comp toSubmodule_injective

@[simp] lemma mem_toSubmodule (S : π.Sub) (x : π) : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

@[ext]
lemma ext {S T : π.Sub} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

instance : PartialOrder π.Sub := .ofSetLike _ _

lemma le_def {S T : π.Sub} : S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → x ∈ T := Iff.rfl

instance : Top π.Sub := ⟨⟨⊤, fun _ {_} _ => trivial⟩⟩

instance : Bot π.Sub :=
  ⟨⟨⊥, fun g {x} hx => by simp [show x = 0 from hx]⟩⟩

instance : BoundedOrder π.Sub where
  le_top _ := le_top (α := Submodule ℂ π)
  bot_le _ := bot_le (α := Submodule ℂ π)

@[simp] lemma mem_top (x : π) : x ∈ (⊤ : π.Sub) := trivial
@[simp] lemma mem_bot (x : π) : x ∈ (⊥ : π.Sub) ↔ x = 0 := Iff.rfl
@[simp] lemma toSubmodule_top : (⊤ : π.Sub).toSubmodule = ⊤ := rfl
@[simp] lemma toSubmodule_bot : (⊥ : π.Sub).toSubmodule = ⊥ := rfl

@[simp] lemma zero_mem (S : π.Sub) : (0 : π) ∈ S := S.toSubmodule.zero_mem
lemma add_mem (S : π.Sub) {x y : π} : x ∈ S → y ∈ S → x + y ∈ S := S.toSubmodule.add_mem
lemma smul_mem (S : π.Sub) (a : ℂ) {x : π} : x ∈ S → a • x ∈ S := S.toSubmodule.smul_mem a

end Sub

/-- Algebraic irreducibility. -/
def Irred (π : SmRep G) : Prop := IsSimpleOrder π.Sub

/-- Fixed vectors. -/
def fixed (π : SmRep G) (S : Set G) : Submodule ℂ π where
  carrier := {x | ∀ g ∈ S, π.ρ g x = x}
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hx g hg := by rw [map_smul, hx g hg]

lemma mem_fixed (S : Set G) (x : π) : x ∈ π.fixed S ↔ ∀ g ∈ S, π.ρ g x = x := Iff.rfl

/-- Open-subgroup invariants have finite dimension. -/
def Admissible (π : SmRep G) : Prop :=
  ∀ K : Subgroup G, IsOpen (K : Set G) → FiniteDimensional ℂ (π.fixed K)

/-- There is an invariant positive Hermitian inner product. -/
def Unitarizable (π : SmRep G) : Prop :=
  ∃ c : InnerProductSpace.Core ℂ π, ∀ g : G, ∀ x y : π,
    c.inner (π.ρ g x) (π.ρ g y) = c.inner x y

variable (G) in
/-- Isomorphism classes. -/
def IsoClass := Quotient (inferInstance : Setoid (SmRep G))

def isoClass (π : SmRep G) : IsoClass G := Quotient.mk _ π

@[simp] lemma isoClass_eq_iff : π.isoClass = σ.isoClass ↔ π.IsIso σ :=
  ⟨Quotient.exact, fun h => by exact Quotient.sound (show π ≈ σ from h)⟩

def IsoClass.out (x : IsoClass G) : SmRep G := Quotient.out x

@[simp] lemma IsoClass.isoClass_out (x : IsoClass G) : x.out.isoClass = x := Quotient.out_eq x

variable (G) in
/-- Irreducible isomorphism classes. -/
def Irr := {x : IsoClass G // x.out.Irred}

namespace Irr

def isoClass (x : Irr G) : IsoClass G := x.val

def out (x : Irr G) : SmRep G := x.isoClass.out

lemma irred (x : Irr G) : x.out.Irred := x.property

@[simp] lemma isoClass_out (x : Irr G) : x.out.isoClass = x.isoClass := x.isoClass.isoClass_out

@[ext]
lemma ext {x y : Irr G} (h : x.isoClass = y.isoClass) : x = y := Subtype.ext h

end Irr

end SmRep
end OAI.NumberTheory.Langlands
