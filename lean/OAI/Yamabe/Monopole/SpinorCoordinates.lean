module
public import OAI.Yamabe.Monopole.SpinorAct
public import OAI.Yamabe.MomentMap.Representation

namespace OAI

/-!
The coefficient representation of the moment map identifies the gauge action and symplectic
pairing in weight coordinates.
-/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Yamabe
open Yamabe.MomentMap (CoefficientSpace pairing normSq J generator direction diagonalCoefficient raise lower circle
  doublet triplet)
open scoped ComplexConjugate

def toMomentCoordinates : Spinor ≃L[ℂ] CoefficientSpace := by
  exact LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => v
    invFun := mk
    left_inv := mk_eta
    right_inv := fun w => funext (mk_apply w)
    map_add' := fun v w => funext (add_apply v w)
    map_smul' := fun c v => funext (smul_apply c v)
  }

@[simp] theorem toMomentCoordinates_apply (v : Spinor) (i : Weight) : toMomentCoordinates v i = v i := by rfl

@[simp] theorem toMomentCoordinates_symm_apply (w : CoefficientSpace) (i : Weight) : toMomentCoordinates.symm w i = w i :=
  mk_apply w i

@[simp] theorem pairing_toMomentCoordinates (v w : Spinor) :
    pairing (toMomentCoordinates v) (toMomentCoordinates w) = inner ℂ v w := by
  simp [pairing, inner_eq]

@[simp] theorem normSq_toMomentCoordinates (v : Spinor) : normSq (toMomentCoordinates v) = ‖v‖^2 := by
  simp [normSq, norm_sq_eq, Complex.normSq_eq_norm_sq]

theorem toMomentCoordinates_j (v : Spinor) : toMomentCoordinates (j v) = J
    (toMomentCoordinates v) := by
  funext i
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [J, MomentMap.sign, jSign, Weight.flip]

@[simp] theorem omega_toMomentCoordinates (v w : Spinor) :
    MomentMap.omega (toMomentCoordinates v) (toMomentCoordinates w) = omega v w := by
  rw [MomentMap.omega, ← toMomentCoordinates_j, pairing_toMomentCoordinates, omega_def]

private theorem coords (r : Fin 3) (i : Axis) :
    cart r (GaugeAlgebra.basis i) = Complex.I * diagonalCoefficient (generator i) r ∧
    upper r (GaugeAlgebra.basis i) = Complex.I * raise (generator i) r ∧
    -conj (upper r (GaugeAlgebra.basis i)) = Complex.I * lower (generator i) r := by
  rcases i with ⟨k,h⟩ | ⟨⟩
  · fin_cases h <;> by_cases e : r = k <;>
      simp [cart, upper, diagonalCoefficient, raise, lower, generator, direction, e, eq_comm (a := k) (b := r)]
  · simp [cart, upper, diagonalCoefficient, raise, lower, generator, direction]

private theorem doublet_coordinates (r : Fin 3) (i : Axis) (u : Fin 2 → ℂ) (a : Fin 2) :
    ∑ b, doubleMat r (GaugeAlgebra.basis i) a b * u b = Complex.I * doublet (generator i) r u a := by
  obtain ⟨hc, hu, hl⟩ := coords r i
  unfold doubleMat
  rw [hc, hl, hu]
  fin_cases a <;> simp [doublet, Fin.sum_univ_two] <;> ring

private theorem triplet_coordinates (i : Axis) (u : Fin 3 → ℂ) (a : Fin 3) :
    ∑ b, tripMat (GaugeAlgebra.basis i) a b * u b = Complex.I * triplet (generator i) u a := by
  obtain ⟨hc, hu, hl⟩ := coords 1 i
  simp only [tripMat, map_mul, Complex.conj_ofReal, ← mul_neg]
  rw [hc, hl, hu]
  fin_cases a <;> simp [triplet, Fin.sum_univ_three] <;> ring

private theorem charge_coordinates (i : Axis) (d : Fin 2) :
    charge (GaugeAlgebra.basis i) d = Complex.I * (MomentMap.sign d * circle (generator i)) := by
  rcases i with ⟨k,h⟩ | ⟨⟩
  · fin_cases h <;> fin_cases d <;> simp [charge, circle, generator, direction]
  · fin_cases d <;> simp [charge, circle, generator, direction, MomentMap.sign]

theorem toMomentCoordinates_act_basis (i : Axis) (v : Spinor) :
    toMomentCoordinates (act (GaugeAlgebra.basis i) v) = Complex.I • MomentMap.act (generator i) (toMomentCoordinates v) := by
  funext w
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp only [toMomentCoordinates_apply, act_inl, Pi.smul_apply, smul_eq_mul, MomentMap.act, mul_add]
    rw [← doublet_coordinates, ← doublet_coordinates, ← doublet_coordinates]
  · simp only [toMomentCoordinates_apply, act_inr, Pi.smul_apply, smul_eq_mul, MomentMap.act, mul_add]
    rw [← doublet_coordinates, ← triplet_coordinates, charge_coordinates, mul_assoc]

theorem toMomentCoordinates_herm_basis (i : Axis) (v : Spinor) :
    toMomentCoordinates (herm (GaugeAlgebra.basis i) v) = MomentMap.act (generator i) (toMomentCoordinates v) := by
  rw [herm_def, map_smul, toMomentCoordinates_act_basis, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

end Yamabe.Monopole.Spinor

end

end OAI
