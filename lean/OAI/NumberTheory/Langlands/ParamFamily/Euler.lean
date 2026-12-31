module

public import OAI.NumberTheory.Langlands.ParamFamily.Defs
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.LFuncBasic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Euler data of a family
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open NumberField Filter

universe u

namespace OAI.NumberTheory.Langlands


namespace ParamFamily

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type u}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]

variable (P : ParamFamily F W)

/-- Unitary at all places. -/
structure Unitary : Prop where
  finite (v) : (P.finite v).Unitary
  infinite (v) : (P.infinite v).Unitary

variable [∀ v, WeilDegree (W v)]

/-- Unramified at almost every finite place. -/
def AlmostUnramified : Prop :=
  ∀ᶠ v in cofinite, (P.finite v).Unramified

variable [∀ v, UpperRam (W v)]

/-- Log conductor including discriminant power. -/
def logConductor : ℝ :=
  P.dim * Real.log |(discr F : ℝ)| + ∑ᶠ v, (P.finite v).artin * v.logNorm

/-- Global Euler data (geometric convention).

Use with `AlmostUnramified` for finite support in the conductor. To interpret local
factors assume the `WeilDegree` q matches the norm of the place. -/
def euler : EulerData F where
  roots v := (P.finite v).eulerRoots
  arch v := (P.infinite v).shifts
  conductor := Real.exp P.logConductor
  conductor_pos := Real.exp_pos _

lemma euler_roots (v : FinPlace F) :
    P.euler.roots v = (P.finite v).eulerRoots := rfl

lemma euler_arch (v : InfinitePlace F) :
    P.euler.arch v = (P.infinite v).shifts := rfl

lemma log_euler_conductor : Real.log P.euler.conductor = P.logConductor :=
  Real.log_exp _

end ParamFamily
end OAI.NumberTheory.Langlands
