module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Representations of affine algebraic groups: definitions

The acting group is a `Preaffine` type with group structure (typically an affine
algebraic group, e.g. a Zariski closed subgroup of GL). The underlying representations
and semisimplicity predicate are Mathlib's. `CoeffRegular` expresses regularity of
matrix coefficients. `Reductive` means linearly reductive, **allowing disconnected
groups**; i.e. every finite-dimensional regular representation is semisimple.

This file also defines weight spaces and the matrix interface.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Module

/-- Regularity of all matrix coefficients. -/
def CoeffRegular {G : Type} [Monoid G] [Preaffine G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ (v : V) (l : Dual ℂ V), Regular fun g => l (ρ g v)

/-- Linear reductivity (over ℂ). No connectedness condition. -/
def Reductive (G : Type) [Group G] [Preaffine G] : Prop :=
  ∀ ⦃V : Type⦄ [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), CoeffRegular ρ → ρ.IsSemisimpleRepresentation

section Weights

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Weight space (ordinary common eigenspace). -/
def charWeight (ρ : Representation k G V) (χ : G →* kˣ) : Submodule k V where
  carrier := {v | ∀ g, ρ g v = (χ g : k) • v}
  zero_mem' _ := by rw [map_zero, smul_zero]
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g, smul_add]
  smul_mem' c _ hx g := by rw [map_smul, hx g, smul_comm]

theorem mem_charWeight {ρ : Representation k G V} {χ : G →* kˣ} {x : V} :
    x ∈ charWeight ρ χ ↔ ∀ g, ρ g x = (χ g : k) • x := Iff.rfl

/-- Weight space for a representation of the multiplicative group. -/
def cocharWeight (ρ : Representation k kˣ V) (i : ℤ) : Submodule k V :=
  charWeight ρ (zpowGroupHom i)

theorem mem_cocharWeight {ρ : Representation k kˣ V} {i : ℤ} {x : V} :
    x ∈ cocharWeight ρ i ↔ ∀ t, ρ t x = (t : k)^i • x := by
  simp [cocharWeight, mem_charWeight]

end Weights

section Matrix

variable {k G n V : Type*} [CommSemiring k] [Fintype n] [DecidableEq n]

/-- From invertible matrices to the representation (acting on columns). -/
def toRep [Monoid G] (f : G →* GL n k) : Representation k G (n → k) :=
  Matrix.toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp ((Units.coeHom _).comp f)

theorem toRep_apply [Monoid G] (f : G →* GL n k) (g : G) (v : n → k) :
    toRep f g v = (f g).val *ᵥ v := rfl

/-- The tautological column representation of a group of matrices. -/
def tautRep (H : Subgroup (GL n k)) : Representation k H (n → k) :=
  toRep H.subtype

theorem tautRep_apply (H : Subgroup (GL n k)) (g : H) (v : n → k) :
    tautRep H g v = g.val.val *ᵥ v := rfl

variable [Group G] [AddCommMonoid V] [Module k V]

/-- Matrices in a basis. -/
def repMatrix (ρ : Representation k G V) (b : Basis n k V) : G →* GL n k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom).comp ρ.asGroupHom

theorem repMatrix_val (ρ : Representation k G V) (b : Basis n k V) (g : G) :
    (repMatrix ρ b g).val = LinearMap.toMatrix b b (ρ g) := rfl

theorem repMatrix_entry (ρ : Representation k G V) (b : Basis n k V)
    (g : G) (i j : n) :
    (repMatrix ρ b g).val i j = b.repr (ρ g (b j)) i := by
  rw [repMatrix_val, LinearMap.toMatrix_apply]

theorem toRep_repMatrix (ρ : Representation k G V) (b : Basis n k V)
    (g : G) (x : V) :
    toRep (repMatrix ρ b) g (b.equivFun x) = b.equivFun (ρ g x) :=
  LinearMap.toMatrix_mulVec_repr b b (ρ g) x

end Matrix

end OAI.NumberTheory.Transcendence.Groups
