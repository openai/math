module
public import OAI.NumberTheory.RankCircuits.NSA.Cast
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

scoped notation "ℝˢ" => fixed Real

/-! Basic real functions; see also Analytic.lean -/

@[internal] def hsqrt (x : ℝˢ) : ℝˢ := ★(Real.sqrt x)

@[internal] def hfloor (x : ℝˢ) : ℤˢ := ★(⌊x⌋)
@[internal] def hceil (x : ℝˢ) : ℤˢ := ★(⌈x⌉)
@[internal] def hnfloor (x : ℝˢ) : ℕˢ := ★(⌊x⌋₊)
@[internal] def hnceil (x : ℝˢ) : ℕˢ := ★(⌈x⌉₊)

end OAI.NumberTheory.RankCircuits.NSA
