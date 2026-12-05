module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Rat

namespace OAI

noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier

@[expose] public section

/-- Minimal data needed for an associative unital ℚ-algebra structure on a *pre-existing*
ℚ-vector space. This lets us export derived instances definitionally extending the additive
instances while hiding their construction. -/
structure ProductData (V : Type*) [AddCommGroup V] [Module ℚ V] where
  e : V
  mul : V → V → V
  left (x : V) : mul e x = x
  right (x : V) : mul x e = x
  assoc (x y z : V) : mul (mul x y) z = mul x (mul y z)
  mul_add (x y z : V) : mul x (y+z) = mul x y + mul x z
  add_mul (x y z : V) : mul (x+y) z = mul x z + mul y z
  mul_smul (x y : V) (r : ℚ) : mul x (r • y) = r • mul x y
  smul_mul (x y : V) (r : ℚ) : mul (r • x) y = r • mul x y

def ProductData.ofAlgebra (V : Type*) [Ring V] [Algebra ℚ V] : ProductData V where
  e := 1
  mul := (· * ·)
  left := one_mul
  right := mul_one
  assoc := mul_assoc
  mul_add := _root_.mul_add
  add_mul := _root_.add_mul
  mul_smul x y r := mul_smul_comm r x y
  smul_mul x y r := smul_mul_assoc r x y

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (D : ProductData V)

abbrev ProductData.toRing (D : ProductData V) : Ring V where
  toAddCommGroup := inferInstance
  mul := D.mul
  one := D.e
  one_mul := D.left
  mul_one := D.right
  mul_assoc := D.assoc
  mul_zero x := show D.mul x 0 = 0 from by simpa only [zero_smul] using D.mul_smul x x 0
  zero_mul x := show D.mul 0 x = 0 from by simpa only [zero_smul] using D.smul_mul x x 0
  left_distrib := D.mul_add
  right_distrib := D.add_mul

abbrev ProductData.toMonopole : letI := D.toRing; Algebra ℚ V :=
  letI := D.toRing
  Algebra.ofModule (fun r x y => D.smul_mul x y r) (fun r x y => D.mul_smul x y r)

end

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
