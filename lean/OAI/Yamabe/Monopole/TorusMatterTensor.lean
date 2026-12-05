module
public import OAI.Yamabe.Monopole.TorusLift
public import OAI.Yamabe.Monopole.SpinorTensor

namespace OAI

/-!
Diagonal action on Spinor.
-/

public section
namespace Yamabe.Monopole.Spinor
open scoped ComplexConjugate

private theorem de (z : Circle) (i) :
    diagEntry z i = (z : ℂ) ^ (![1,-1] i : ℤ) := by
  fin_cases i <;> simp [diagEntry, ← Circle.coe_inv_eq_conj]

private theorem sq (z : Circle) (i k) :
    square (Matrix.diagonal (diagEntry z)) i k =
      if i = k then (z : ℂ) ^ (![2,0,-2] i : ℤ) else 0 := by
  fin_cases i <;> fin_cases k <;> simp [square, de, zpow_ofNat, pow_two]

theorem gaugeLift0_lift (d : DiagonalTorus) (v : Spinor) (w : Weight) :
    gaugeLift0 (DiagonalTorus.lift d) v w = (w.char d : ℂ) * v w := by
  rcases w with ⟨a,b,c⟩|⟨a,b,u⟩
  · simp [gaugeLift0_inl, mat_diag, Matrix.diagonal_apply, de,
      Weight.char_apply, Fin.prod_univ_four, Weight.coeff]
  · simp [gaugeLift0_inr, mat_diag, sq, Matrix.diagonal_apply, de,
      Weight.char_apply, Fin.prod_univ_four, Weight.coeff]

end Yamabe.Monopole.Spinor

end

end OAI
