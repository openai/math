module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinorSpace
public import OAI.Yamabe.Monopole.SpinSD

namespace OAI

/-! # Configuration values

All fields are represented by functions on `X`.

An element of `Config X` can be interpreted either as an actual configuration
(its components are a gauge connection and a positive spinor) or as a
configuration **difference** (a Lie algebra valued one-form, and a positive spinor).
These have different smoothness and gauge-action rules.
-/

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole
open Yamabe.Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (X)

/-- Configuration fiber. -/
abbrev ConfigurationFiber := (TangentFiber X →L[ℝ] GaugeAlgebra) × Spinor

/-- Configuration fields in reference frames. -/
abbrev Configuration := X → ConfigurationFiber X

/-- Output fiber. -/
abbrev EquationFiber := DualityComponents GaugeAlgebra × Spinor

end

/-- Output fields in reference frames. -/
abbrev Output (X : Type) := X → EquationFiber

namespace Configuration

/-- The gauge connection (or, in a difference, a one-form). -/
def A (z : Configuration X) : X → TangentFiber X →L[ℝ] GaugeAlgebra := fun x => (z x).1

/-- The positive spinor. -/
def v (z : Configuration X) : X → Spinor := fun x => (z x).2

/-- Build a configuration from its components. -/
def pair (a : X → TangentFiber X →L[ℝ] GaugeAlgebra) (u : X → Spinor) : Configuration X :=
  fun x => (a x, u x)

section
variable (z w : Configuration X) (a : X → TangentFiber X →L[ℝ] GaugeAlgebra) (u : X → Spinor) (x : X)

theorem A_apply : z.A x = (z x).1 := rfl
theorem v_apply : z.v x = (z x).2 := rfl
theorem pair_apply : pair a u x = (a x, u x) := rfl

@[simp] theorem pair_A : (pair a u).A = a := rfl
@[simp] theorem pair_v : (pair a u).v = u := rfl
@[simp] theorem pair_A_v : pair z.A z.v = z := rfl

theorem ext {z w : Configuration X} (hA : z.A = w.A) (hv : z.v = w.v) : z = w :=
  funext fun y => Prod.ext (congrFun hA y) (congrFun hv y)

theorem eq_iff : z = w ↔ z.A = w.A ∧ z.v = w.v :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ext h.1 h.2⟩

theorem eqOn_iff (s : Set X) :
    Set.EqOn z w s ↔ Set.EqOn z.A w.A s ∧ Set.EqOn z.v w.v s :=
  ⟨fun h => ⟨fun ⦃_⦄ hx => congrArg Prod.fst (h hx), fun ⦃_⦄ hx => congrArg Prod.snd (h hx)⟩,
    fun h ⦃_⦄ hx => Prod.ext (h.1 hx) (h.2 hx)⟩

end

@[simp] theorem zero_A : (0 : Configuration X).A = 0 := rfl
@[simp] theorem zero_v : (0 : Configuration X).v = 0 := rfl

@[simp] theorem add_A (z w : Configuration X) : (z + w).A = z.A + w.A := rfl
@[simp] theorem add_v (z w : Configuration X) : (z + w).v = z.v + w.v := rfl

@[simp] theorem neg_A (z : Configuration X) : (-z).A = -z.A := rfl
@[simp] theorem neg_v (z : Configuration X) : (-z).v = -z.v := rfl

@[simp] theorem sub_A (z w : Configuration X) : (z - w).A = z.A - w.A := rfl
@[simp] theorem sub_v (z w : Configuration X) : (z - w).v = z.v - w.v := rfl

@[simp] theorem smul_A (t : ℝ) (z : Configuration X) : (t • z).A = t • z.A := rfl
@[simp] theorem smul_v (t : ℝ) (z : Configuration X) : (t • z).v = t • z.v := rfl

end Configuration
end Yamabe.Monopole

end

end

end OAI
