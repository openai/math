module

public import OAI.NumberTheory.Langlands.URep.Class.Invariants
public import OAI.NumberTheory.Langlands.UOpsBasic
public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import OAI.NumberTheory.Langlands.FRep.Unitary

/-!
# Semiring of unitary classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable (G) in
/-- Unitary representations form a subsemiring. -/
def subsemiring : Subsemiring (FRep.Class ℂ G) where
  carrier := {x | x.UNITARY}
  zero_mem' := FRep.Class.unitary_zero
  one_mem' := FRep.Class.unitary_one
  add_mem' := FRep.Class.UNITARY.add
  mul_mem' := FRep.Class.UNITARY.mul

instance : CommSemiring (Class G) := inferInstanceAs (CommSemiring (subsemiring G))

variable (G) in
/-- `toClass` as a semiring hom. -/
def toClassHom : Class G →+* FRep.Class ℂ G := (subsemiring G).subtype

variable (x y : Class G)

@[simp] theorem toClassHom_apply : toClassHom G x = x.toClass := rfl

@[simp] theorem toClass_zero : (0 : Class G).toClass = 0 := rfl

@[simp] theorem toClass_one : (1 : Class G).toClass = 1 := rfl

@[simp] theorem toClass_add : (x + y).toClass = x.toClass + y.toClass := rfl

@[simp] theorem toClass_mul : (x * y).toClass = x.toClass * y.toClass := rfl

/-- Contragredient. -/
def dual : Class G := ⟨x.toClass.dual, x.unitary.dual⟩

@[simp] theorem toClass_dual : x.dual.toClass = x.toClass.dual := rfl

/-- Restriction/pullback. -/
def comp (f : H →ₜ* G) : Class H := ⟨x.toClass.comp f, x.unitary.comp _ f.continuous⟩

@[simp] theorem toClass_comp (f : H →ₜ* G) : (x.comp f).toClass = x.toClass.comp f := rfl

/-- Class of a unitary character. -/
def line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) : Class G :=
  (FRep.line χ).ucl (FRep.unitary_line _ χ.continuous hu)

@[simp] theorem toClass_line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    (line χ hu).toClass = (FRep.line χ).cl := rfl

end OAI.NumberTheory.Langlands.URep.Class
