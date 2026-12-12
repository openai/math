module

public import OAI.Yamabe.Monopole.TorusLieCoord

/-!
The reference complex structure rotates each root plane and acts on the Cartan subalgebra
by quaternionic multiplication.
-/

namespace OAI

public noncomputable section

namespace Yamabe.Monopole
open scoped Quaternion RealInnerProductSpace
open Complex (I)

namespace Axis

/-- Cartan pairing for the monomial action; trivial off Cartan. -/
@[expose] def polarizationAxis : Axis → Axis
  | .inl (r, h) => if h = 0 then ![.inl (1, 0), .inl (0, 0), .inr ()] r else .inl (r, h)
  | .inr _ => .inl (2, 0)

/-- Multiplier for the monomial action (at the output index). -/
@[expose] def polarizationFactor : Axis → ℂ
  | .inl (r, h) => ![![-1, 1, -1] r, I, -I] h
  | .inr _ => 1

variable (r : Fin 3) (a : Axis)

@[simp] theorem polarizationAxis_one : polarizationAxis (.inl (r, 1)) = .inl (r, 1) := rfl
@[simp] theorem polarizationAxis_two : polarizationAxis (.inl (r, 2)) = .inl (r, 2) := rfl

theorem polarizationAxis_off (r h : Fin 3) (hh : h ≠ 0) :
    polarizationAxis (.inl (r, h)) = .inl (r, h) := ite_eq_right hh

@[simp] theorem polarizationFactor_one : polarizationFactor (.inl (r, 1)) = I := rfl
@[simp] theorem polarizationFactor_two : polarizationFactor (.inl (r, 2)) = -I := rfl

@[simp] theorem polarizationAxis_polarizationAxis : a.polarizationAxis.polarizationAxis = a := by
  revert a
  decide

@[simp] theorem coeff_polarizationAxis : a.polarizationAxis.coeff = a.coeff := by
  funext i
  revert a i
  decide

@[simp] theorem char_polarizationAxis : a.polarizationAxis.char = a.char := by simp [char]
@[simp] theorem eval_polarizationAxis : a.polarizationAxis.eval = a.eval := by simp [eval]

end Axis

namespace GaugeAlgebra
namespace Polar

/-- Cartan coordinates as one quaternion. -/
def cartanCoordinates : GaugeAlgebra →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun x := ⟨x (.inl (0, 0)), x (.inl (1, 0)), x (.inl (2, 0)), x (.inr ())⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
}

private def quaternionCoordinates : ℍ →L[ℝ] TorusAngles := LinearMap.toContinuousLinearMap {
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  map_add' := by intros; funext i; fin_cases i <;> rfl
  map_smul' := by intros; funext i; fin_cases i <;> rfl
}

def cartanInclusion : ℍ →L[ℝ] GaugeAlgebra := TorusAngles.lie ∘L quaternionCoordinates

/-- Rotate the root planes, discard Cartan. -/
def rootRotation : GaugeAlgebra →L[ℝ] GaugeAlgebra := LinearMap.toContinuousLinearMap {
  toFun x := GaugeAlgebra.mk (fun r => ImaginaryQuaternion.mk 0 (x (.inl (r, 2))) (-x (.inl (r, 1)))) 0
  map_add' := by
    intro x y
    apply ext_pr
    · intro r; ext h; fin_cases h <;> simp [add_comm]
    · simp
  map_smul' := by
    intro c x
    apply ext_pr
    · intro r; ext h; fin_cases h <;> simp
    · simp
}

/-- Left `q` on Cartan; multiplication by i on raising roots. -/
@[expose] def family (q : ℍ) : GaugeAlgebra →L[ℝ] GaugeAlgebra :=
  cartanInclusion ∘L ContinuousLinearMap.mul ℝ ℍ q ∘L cartanCoordinates + rootRotation

variable (q : ℍ) (x : GaugeAlgebra) (r : Fin 3)

theorem cartanCoordinates_def :
    cartanCoordinates x = ⟨x (.inl (0, 0)), x (.inl (1, 0)), x (.inl (2, 0)), x (.inr ())⟩ := by rfl

private theorem family_def :
    family q x = TorusAngles.lie (quaternionCoordinates (q * cartanCoordinates x)) +
      GaugeAlgebra.mk (fun r => ImaginaryQuaternion.mk 0 (x (.inl (r, 2))) (-x (.inl (r, 1)))) 0 := rfl

theorem family_Z :
    family q x (.inl (r, 0)) =
      ![(q * cartanCoordinates x).re, (q * cartanCoordinates x).imI, (q * cartanCoordinates x).imJ] r := by
  simp only [family_def, add_apply, TorusAngles.lie_inl, ↓reduceIte, mk_inl, ImaginaryQuaternion.mk_apply,
    Matrix.cons_val_zero, add_zero]
  fin_cases r <;> rfl

theorem family_X : family q x (.inl (r, 1)) = x (.inl (r, 2)) := by simp [family_def]

theorem family_Y : family q x (.inl (r, 2)) = -x (.inl (r, 1)) := by simp [family_def]

theorem family_D : family q x (.inr ()) = (q * cartanCoordinates x).imK := by
  simp only [family_def, add_apply, TorusAngles.lie_inr, mk_inr, add_zero]
  rfl

theorem cartanCoordinates_family : cartanCoordinates (family q x) = q * cartanCoordinates x := by
  rw [cartanCoordinates_def, family_Z, family_Z, family_Z, family_D]
  rfl

theorem family_sq (h : q * q = -1) : family q ^ 2 = -1 := by
  rw [pow_two]
  ext x : 1
  change family q (family q x) = -x
  ext a
  rcases a with ⟨r, i⟩ | ⟨⟩
  · fin_cases i
    · change family q (family q x) (.inl (r, 0)) = _
      rw [family_Z, cartanCoordinates_family, ← mul_assoc, h, neg_one_mul, cartanCoordinates_def]
      fin_cases r <;> rfl
    · simp [family_X, family_Y]
    · simp [family_Y, family_X]
  · rw [family_D, cartanCoordinates_family, ← mul_assoc, h, neg_one_mul, cartanCoordinates_def]
    rfl

private theorem inner_split (x y : GaugeAlgebra) :
    ⟪x, y⟫ = ⟪cartanCoordinates x, cartanCoordinates y⟫ +
      ∑ r, (x (.inl (r, 1)) * y (.inl (r, 1)) + x (.inl (r, 2)) * y (.inl (r, 2))) := by
  rw [inner_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, Quaternion.inner_def, cartanCoordinates_def]
  abel

theorem mul_skew_left (h : star q = -q) (u v : ℍ) :
    ⟪q * u, v⟫ = -⟪u, q * v⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, h, ← mul_assoc u, mul_neg,
    Quaternion.re_neg, neg_neg, mul_assoc, Sp1.re_mul_comm]

theorem mul_skew_right (h : star q = -q) (u v : ℍ) :
    ⟪u * q, v⟫ = -⟪u, v * q⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, h, ← mul_assoc u, mul_neg,
    neg_mul, Quaternion.re_neg, neg_neg]

theorem family_skew (h : star q = -q) (x y : GaugeAlgebra) :
    ⟪family q x, y⟫ = -⟪x, family q y⟫ := by
  rw [inner_split, inner_split, cartanCoordinates_family, cartanCoordinates_family, mul_skew_left q h, neg_add,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [family_X, family_Y]
    ring

@[expose] def qi : ℍ := ⟨0, 1, 0, 0⟩

theorem qi_sq : qi * qi = -1 := by ext <;> simp [qi]

theorem star_qi : star qi = -qi := by ext <;> simp [qi]

end Polar

open Polar

/-- Reference complex structure on the gauge Lie algebra. -/
def referenceStructure : GaugeAlgebra →L[ℝ] GaugeAlgebra := family qi

theorem referenceStructure_def : referenceStructure = family qi := by rfl

theorem referenceStructure_sq : referenceStructure ^ 2 = -1 := family_sq _ qi_sq

theorem referenceStructure_skew (x y : GaugeAlgebra) :
    ⟪referenceStructure x, y⟫ = -⟪x, referenceStructure y⟫ := family_skew _ star_qi x y

theorem referenceStructure_referenceStructure (x : GaugeAlgebra) : referenceStructure
    (referenceStructure x) = -x :=
  DFunLike.congr_fun (show referenceStructure * referenceStructure = -1 from pow_two referenceStructure ▸ referenceStructure_sq) x

theorem norm_referenceStructure (x : GaugeAlgebra) : ‖referenceStructure x‖ = ‖x‖ := by
  simp only [norm_eq_sqrt_real_inner, referenceStructure_skew x (referenceStructure x), referenceStructure_referenceStructure, inner_neg_right, neg_neg]

theorem referenceStructure_Z (x : GaugeAlgebra) (r : Fin 3) :
    referenceStructure x (.inl (r, 0)) = ![-x (.inl (1, 0)), x (.inl (0, 0)), -x (.inr ())] r := by
  simp [referenceStructure, family_Z, cartanCoordinates_def, qi]

theorem referenceStructure_X (x : GaugeAlgebra) (r : Fin 3) : referenceStructure x
    (.inl (r, 1)) = x (.inl (r, 2)) := family_X _ _ _

theorem referenceStructure_Y (x : GaugeAlgebra) (r : Fin 3) : referenceStructure x
    (.inl (r, 2)) = -x (.inl (r, 1)) := family_Y _ _ _

theorem referenceStructure_D (x : GaugeAlgebra) : referenceStructure x (.inr ()) = x
    (.inl (2, 0)) := by simp [referenceStructure, family_D, cartanCoordinates_def, qi]

theorem root_referenceStructure (a : Axis) (x : GaugeAlgebra) :
    root a (referenceStructure x) = a.polarizationFactor * root a.polarizationAxis x := by
  have hz (r : Fin 3) (x : GaugeAlgebra) : root (.inl (r, 0)) x = x (.inl (r, 0)) := rfl
  have hd (x : GaugeAlgebra) : root (.inr ()) x = x (.inr ()) := rfl
  have ho (r : Fin 3) : ImaginaryQuaternion.root 1 (pr r (referenceStructure x)) = I * ImaginaryQuaternion.root 1 (pr r x) := by
    rw [ImaginaryQuaternion.root_one, ImaginaryQuaternion.root_one, ← mul_div_assoc]
    simp [referenceStructure_X, referenceStructure_Y, mul_sub, ← mul_assoc, add_comm]
  rcases a with ⟨r, h⟩ | ⟨⟩
  · fin_cases h
    · fin_cases r <;> simp [hz, hd, Axis.polarizationAxis, Axis.polarizationFactor, referenceStructure_Z]
    · simp [root_inl, ho]
    · simp [root_inl, ImaginaryQuaternion.root_two_eq, ho]
  · simp [hz, hd, Axis.polarizationAxis, Axis.polarizationFactor, referenceStructure_D]

theorem referenceStructure_mem {s : Finset (Fin 3)} {x : GaugeAlgebra}
    (hx : x ∈ CentralizerAlgebra s) : referenceStructure x ∈ CentralizerAlgebra s := by
  rw [CentralizerAlgebra.mem_root] at hx ⊢
  intro r hr h hh
  rw [root_referenceStructure, Axis.polarizationAxis_off r h hh, hx r hr h hh, mul_zero]

end GaugeAlgebra
end Yamabe.Monopole

end

end OAI
