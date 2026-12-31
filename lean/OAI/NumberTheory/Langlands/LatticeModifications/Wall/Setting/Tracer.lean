module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Basic.Real.Basic

/-!
# Trace on locally constant functions of the labels
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting

open MulOpposite

variable {R : Roster}

/-- A functional on real locally constant functions. -/
abbrev Trace (D : Setting R) :=
  LocallyConstant D.Stone ℝ →ₗ[ℝ] ℝ

structure Balanced (D : Setting R) (ν : D.Trace) : Prop where
  nonneg (f) : (∀ d, 0 ≤ f d) → 0 ≤ ν f
  invariant (f g) (j : R.JAll) : (∀ d, f d = g (op j • d)) → ν f = ν g

structure Average (D : Setting R) (ν : D.Trace) : Prop extends D.Balanced ν where
  total : ν 1 = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
