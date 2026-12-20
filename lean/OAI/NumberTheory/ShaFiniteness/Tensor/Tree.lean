module
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs

/-!
# Binary interpolation trees

Used to combine finitely many scales in tensorization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

/-- Ordered binary interpolation tree with leaf labels. -/
inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : I)

namespace Blend

variable {α X : Type*}

/-- Interpolate values on the leaves via geodesics. -/
@[simp] def eval [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

/-- Average values on the leaves according to interpolation weights. -/
@[simp] def avg (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + t * avg f r

end Blend
end OAI.NumberTheory.ShaFiniteness
