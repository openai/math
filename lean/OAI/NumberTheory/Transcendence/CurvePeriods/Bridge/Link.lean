module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Spec

/-!
# Bridge links in the assembly

The key obstruction given raw bridges will be proved by the descent.
To complete the obstruction, it remains to construct exchanges; this is
where the curve-specific inputs will enter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Arith

def KeyFromBridge : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y],
      AdmitsBridge Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

def KeyFromSwap : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y],
      AdmitsSwap Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

theorem KeyFromSwap.assemblyStep (down : KeyFromBridge) (bridge : SwapToBridge) :
    KeyFromSwap := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ _ swap
  exact down D hH hL (bridge swap)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
