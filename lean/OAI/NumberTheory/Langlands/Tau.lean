module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Basic.Real.Basic

/-!
# Central depth operations

The additive monoid of nonnegative real numbers acts centrally on the category.
The operation attached to depth `t` is written `tau t`. For convenience, at negative
depths we use the rest value (identity morphism), so the action law is for
nonnegative arguments.

In a local arithmetic model this is the action by powers of a scalar of given
depth. This usage is motivated for example by the prefix transitions in the
discussion of windows and formal local bundles (Paper 1).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- An action of nonnegative depths by natural endomorphisms of the identity. -/
class Tau (C : Ac) where
  /-- Transition through depth `t`. The identity also for negative `t`. -/
  tau (t : ℝ) (X : C) : Mor X X
  tau_nonpos {t : ℝ} (ht : t ≤ 0) (X : C) : tau t X = aid X
  tau_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : C) :
    tau (s + t) X = tau s X ≫ₐ tau t X
  tau_nat (t : ℝ) {X Y : C} (f : Mor X Y) : tau t X ≫ₐ f = f ≫ₐ tau t Y

export Tau (tau tau_nonpos tau_add tau_nat)

@[simp]
theorem tau_zero {C : Ac} [Tau C] (X : C) : tau 0 X = aid X :=
  tau_nonpos le_rfl X

end OAI.NumberTheory.Langlands
