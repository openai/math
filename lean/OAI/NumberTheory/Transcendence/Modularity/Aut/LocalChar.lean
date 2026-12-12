module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Smooth complex characters
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity

/-- Smooth complex character. -/
structure SmChar (G : Type*) [Group G] [TopologicalSpace G] extends G →* ℂ where
  lc' : IsLocallyConstant toFun

namespace SmChar

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

instance : FunLike (SmChar G) G ℂ where
  coe f := f.toMonoidHom
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (SmChar G) G ℂ where
  map_one f := map_one f.toMonoidHom
  map_mul f := map_mul f.toMonoidHom

variable (f g : SmChar G) (x : G)

@[simp] theorem coe_toMonoidHom : ⇑f.toMonoidHom = f := rfl

theorem lc : IsLocallyConstant f := f.lc'

@[ext] theorem ext {f g : SmChar G} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem ne_zero : f x ≠ 0 := ((Group.isUnit x).map f).ne_zero

instance : One (SmChar G) := ⟨⟨1, IsLocallyConstant.const 1⟩⟩
instance : Mul (SmChar G) := ⟨fun a b => ⟨a.toMonoidHom * b.toMonoidHom, a.lc.mul b.lc⟩⟩
instance : Inv (SmChar G) := ⟨fun a => ⟨invMonoidHom.comp a.toMonoidHom, a.lc.inv⟩⟩

@[simp] theorem one_apply : (1 : SmChar G) x = 1 := rfl
@[simp] theorem mul_apply : (f * g) x = f x * g x := rfl
@[simp] theorem inv_apply : f⁻¹ x = (f x)⁻¹ := rfl

instance : CommGroup (SmChar G) where
  mul_assoc a b c := ext fun _ => mul_assoc _ _ _
  mul_comm a b := ext fun _ => mul_comm _ _
  one_mul _ := by ext; simp
  mul_one _ := by ext; simp
  inv_mul_cancel _ := by ext; simp

/-- Evaluation hom. -/
def eval (x : G) : SmChar G →* ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem div_apply : (f / g) x = f x / g x := map_div (eval x) f g
@[simp] theorem pow_apply (n : ℕ) : (f ^ n) x = f x ^ n := map_pow (eval x) f n
@[simp] theorem zpow_apply (n : ℤ) : (f ^ n) x = f x ^ n := map_zpow (eval x) f n

/-- Restriction. -/
def pull (u : H →* G) (h : Continuous u) : SmChar G →* SmChar H where
  toFun f := ⟨f.toMonoidHom.comp u, f.lc.comp_continuous h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem pull_apply (u : H →* G) (h : Continuous u) (y : H) :
    pull u h f y = f (u y) := rfl

end SmChar
end OAI.NumberTheory.Transcendence.Modularity
