module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Press

/-!
# Shifting by auxiliary words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

variable {R : Arith} [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

/-- Word with commuting shifts. -/
structure Dial (T : Press R) (G : Type) [CommGroup G] (U : Type) (W : Reg R) where
  leaf : Leaf T U W
  fly : G → U → U
  one u : fly 1 u = u
  mul g h u : fly (g*h) u = fly h (fly g u)

namespace Dial
variable (d : Dial T G U W)

def rotator (p : Leaf T G W) : Dial T G G W where
  leaf := p
  fly g u := u*g
  one := mul_one
  mul _ _ _ := (mul_assoc ..).symm

def pad (p : Leaf T A X) : Dial T G (A × U) (X ⊗ᵣ W) where
  leaf := p ⊗ₚ d.leaf
  fly g z := (z.1, d.fly g z.2)
  one _ := Prod.ext rfl (d.one _)
  mul _ _ _ := Prod.ext rfl (d.mul ..)

def keying (t : A → G) : Equiv.Perm (A × U) where
  toFun z := (z.1, d.fly (t z.1) z.2)
  invFun z := (z.1, d.fly (t z.1)⁻¹ z.2)
  left_inv z := by simp only [← d.mul, mul_inv_cancel, d.one, Prod.mk.eta]
  right_inv z := by simp only [← d.mul, inv_mul_cancel, d.one, Prod.mk.eta]

lemma keying_apply (t : A → G) (z) :
    d.keying t z = (z.1, d.fly (t z.1) z.2) := rfl

lemma keying_symm_apply (t : A → G) (z) :
    (d.keying t).symm z = (z.1, d.fly (t z.1)⁻¹ z.2) := rfl

/-- Turn the dial according to a fresh word. -/
def lever (p : Leaf T A X) (t : A → G) : Link (X ⊗ᵣ W) (X ⊗ᵣ W) :=
  (p ⊗ₚ d.leaf).go (p ⊗ₚ d.leaf) (d.keying t)

end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
