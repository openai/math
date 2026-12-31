module

public import OAI.NumberTheory.Langlands.WD.ClassUnram
public import OAI.NumberTheory.Langlands.WDTwist

/-!
# Complex twists of isomorphism classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {W : Type}
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Twist by the z-th power of the norm. -/
def Class.twist (x : Class ℂ W) (z : ℂ) := x.unram (qCpow W z)

@[simp] theorem cl_twist (X : WD ℂ W) (z : ℂ) : (X.twist z).cl = X.cl.twist z :=
  X.cl_unram _

namespace Class

variable (x y : Class ℂ W) (a b : ℂ)

@[simp] theorem twist_zero : x.twist 0 = x := by simp [twist]

@[simp] theorem twist_twist : (x.twist a).twist b = x.twist (a + b) := by
  simp only [twist, unram_unram, qCpow_add]

theorem dual_twist : (x.twist a).dual = x.dual.twist (-a) := by
  simp only [twist, dual_unram, qCpow_neg]

theorem twist_mul_twist : x.twist a * y.twist b = (x * y).twist (a + b) := by
  simp only [twist, unram_mul_unram, qCpow_add]

theorem twist_intCast (i : ℤ) : x.twist i = x.tate i := by
  rw [twist, tate_eq_unram, qCpow_intCast]

end Class

end OAI.NumberTheory.Langlands.WD
