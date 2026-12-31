module

public import OAI.NumberTheory.Langlands.Param.TimeBlocks
public import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
public import OAI.NumberTheory.Langlands.UOpsDual
public import OAI.NumberTheory.Langlands.URep.Class.Terms

/-!
# Unitary simples and time blocks

Compatibility with operations on `UDual` and `URep.Class`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace UDual

variable (σ : UDual G) (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1)

theorem toParam_val : σ.val.toParam = σ.toParam := rfl

@[simp] theorem toParam_one : (1 : UDual G).toParam = 1 :=
  URep.Class.toParam_one

@[simp] theorem toParam_dual [ContinuousInv G] : σ.dual.toParam = σ.toParam.dual :=
  σ.val.toParam_dual

@[simp] theorem toParam_comp (f : H →ₜ* G) (hf : Function.Surjective f) :
    (σ.comp f hf).toParam = σ.toParam.comp f :=
  σ.val.toParam_comp f

@[simp] theorem toParam_line : (line χ hu).toParam = Param.line χ :=
  URep.Class.toParam_line χ hu

@[simp] theorem toParam_twist :
    (σ.twist χ hu).toParam = σ.toParam * Param.line χ := by
  simp [toParam]

end UDual

namespace URep.Class

variable (x y : Class G)

theorem factors_toParam : x.toParam.factors = x.terms.map UDual.toParam := by
  apply Param.factors_eq
  · simp
  · have h := congrArg toParam x.sum_terms
    rw [toParam_multiset_sum, Multiset.map_map] at h
    exact h

theorem toParam_le_iff : x.toParam ≤ y.toParam ↔ x.terms ≤ y.terms := by
  rw [← Param.factors_le_iff, factors_toParam, factors_toParam,
    Multiset.map_le_map_iff UDual.toParam_injective]

theorem mem_terms_iff_toParam_le (σ : UDual G) :
    σ ∈ x.terms ↔ σ.toParam ≤ x.toParam := by
  rw [← σ.simple_toParam.mem_factors, factors_toParam]
  simp

theorem timeBlocks_toParam [HasTime G] :
    x.toParam.timeBlocks = x.terms.map (fun σ => (σ, 0)) := by
  apply Param.timeBlocks_eq
  simp only [Multiset.map_map, Function.comp_def, Param.timeBlock_zero, ← factors_toParam,
    Param.sum_factors]

theorem timeBlocks_twist_toParam [HasTime G] (z : ℝ) :
    (x.toParam.twist z).timeBlocks = x.terms.map (fun σ => (σ, z)) := by
  rw [Param.timeBlocks_twist, timeBlocks_toParam]
  simp

end URep.Class

namespace Param

open HasTime

variable [HasTime G] (P Q : Param G) (σ τ : UDual G) (x y : ℝ)

@[simp] theorem timeBlocks_one : (1 : Param G).timeBlocks = {(1, 0)} :=
  UDual.toParam_one (G := G) ▸ timeBlocks_toParam 1

@[simp] theorem dual_timeBlock [ContinuousInv G] :
    (timeBlock σ x).dual = timeBlock σ.dual (-x) := by
  simp [timeBlock]

theorem timeBlocks_dual [ContinuousInv G] :
    P.dual.timeBlocks = P.timeBlocks.map fun b => (b.1.dual, -b.2) := by
  induction P using time_induction <;> simp [*]

section Comp
variable [HasTime H] (f : H →ₜ* G) (ht : ∀ z, time (f z) = time z)
include ht

theorem comp_timeBlock (hf : Function.Surjective f) :
    (timeBlock σ x).comp f = timeBlock (σ.comp f hf) x := by
  simp [timeBlock, comp_twist _ _ f ht]

theorem timeBlocks_comp_surjective (hf : Function.Surjective f) :
    (P.comp f).timeBlocks = P.timeBlocks.map fun b => (b.1.comp f hf, b.2) := by
  induction P using time_induction <;> simp [*, comp_timeBlock _ _ f ht hf]

theorem timeBlocks_comp_timeBlock :
    ((timeBlock σ x).comp f).timeBlocks = (σ.val.comp f).terms.map fun τ => (τ, x) := by
  rw [timeBlock, comp_twist _ _ f ht, ← URep.Class.timeBlocks_twist_toParam,
    URep.Class.toParam_comp]
  rfl

theorem timeBlocks_comp :
    (P.comp f).timeBlocks = P.timeBlocks.bind fun b =>
      (b.1.val.comp f).terms.map fun τ => (τ, b.2) := by
  induction P using time_induction <;> simp [*, timeBlocks_comp_timeBlock _ _ f ht]

end Comp

theorem mul_line_timeBlock (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    timeBlock σ x * line χ = timeBlock (σ.twist χ hu) x := by
  rw [timeBlock, timeBlock, UDual.toParam_twist, twist_mul]

theorem timeBlocks_mul_line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    (P * line χ).timeBlocks = P.timeBlocks.map fun b => (b.1.twist χ hu, b.2) := by
  induction P using time_induction <;> simp [add_mul, *, mul_line_timeBlock _ _ χ hu]

theorem timeBlocks_mul_block :
    (timeBlock σ x * timeBlock τ y).timeBlocks =
      (σ.val * τ.val).terms.map fun r => (r, x + y) := by
  rw [← URep.Class.timeBlocks_twist_toParam, URep.Class.toParam_mul, timeBlock, timeBlock,
    twist_mul_twist, Complex.ofReal_add]
  rfl

theorem timeBlocks_mul :
    (P * Q).timeBlocks = P.timeBlocks.bind fun b => Q.timeBlocks.bind fun c =>
      (b.1.val * c.1.val).terms.map fun r => (r, b.2 + c.2) := by
  induction P using time_induction with
  | zero => simp
  | add => simp [add_mul, *]
  | block σ x =>
    rw [timeBlocks_timeBlock, Multiset.singleton_bind]
    induction Q using time_induction <;> simp [mul_add, *, timeBlocks_mul_block]

end Param
end OAI.NumberTheory.Langlands
