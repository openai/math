module
public import OAI.Yamabe.Monopole.GaugeCoveringGroup
public import OAI.Yamabe.Monopole.SpinCore

namespace OAI

/-!
# Quaternion offsets

Central calculations with the `Sp1` elements needed in constructing the
canonical `Pin`-invariant spinor and the core model's special rotations.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical

open Monopole
open scoped Quaternion

/-- 1/√2 -/
private def r : ℝ := Real.sqrt 2 / 2

private lemma rr : r * r = 1 / 2 := by
  unfold r
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private lemma nk {q : ℍ}
    (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    ‖q‖ = 1 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, h, one_pow]

private def rob : Sp1 := Sp1.mk ⟨0, 0, r, -r⟩ (nk (by norm_num [sq, rr]))
private def roc : Sp1 := Sp1.mk ⟨0, 0, r, r⟩ (nk (by norm_num [sq, rr]))

/-- Offset of the calibration representative for the canonical spinor.

`(k, (j-k)/√2, (j+k)/√2, 1)`. -/
@[no_expose] def offset : CoveringGaugeGroup := CoveringGaugeGroup.mk ![Sp1.k, rob, roc] 1

private lemma pr_offset (n : Fin 3) :
    CoveringGaugeGroup.pr n offset = ![Sp1.k, rob, roc] n := rfl

/-- Conjugation negates the torus direction in each factor. -/
lemma diag_mul_offset (n : Fin 3) (z : Circle) :
    Sp1.diag z * CoveringGaugeGroup.pr n offset =
      CoveringGaugeGroup.pr n offset * (Sp1.diag z)⁻¹ := by
  rw [pr_offset]
  fin_cases n <;> ext <;> simp [rob, roc, ImaginaryQuaternion.X] <;> ring

lemma offset_mul_i (n : Fin 3) :
    CoveringGaugeGroup.pr n offset * Sp1.i = (-Sp1.i) * CoveringGaugeGroup.pr n offset := by
  rw [pr_offset]
  fin_cases n <;> ext <;> simp [rob, roc, ImaginaryQuaternion.X, ImaginaryQuaternion.Z]

/-- Offset turns diagonal j to the inverse j-rotor of the calibration representative. -/
lemma j_mul_offset (n : Fin 3) :
    Sp1.j * CoveringGaugeGroup.pr n offset =
      CoveringGaugeGroup.pr n offset * (![Sp1.j, Sp1.k, -Sp1.k] n)⁻¹ := by
  rw [pr_offset]
  fin_cases n <;> ext <;> simp [rob, roc, ImaginaryQuaternion.X, ImaginaryQuaternion.Y]

/-- Deck element in adapted frame. -/
def sheet : CoveringGaugeGroup := CoveringGaugeGroup.mk ![-1, Sp1.i, Sp1.i] 1

lemma diag_mul_sheet (n : Fin 3) (z : Circle) :
    Sp1.diag z * CoveringGaugeGroup.pr n sheet = CoveringGaugeGroup.pr n sheet * Sp1.diag z := by
  fin_cases n <;> ext <;> simp [sheet, ImaginaryQuaternion.Z]

lemma j_mul_sheet (n : Fin 3) :
    Sp1.j * CoveringGaugeGroup.pr n sheet =
      CoveringGaugeGroup.pr n sheet * Sp1.j * (![1, -1, -1] n) := by
  fin_cases n <;> ext <;> simp [sheet, ImaginaryQuaternion.Y, ImaginaryQuaternion.Z]

private def switchRotor : Sp1 := Sp1.mk ⟨0, r, -r, 0⟩ (nk (by norm_num [sq, rr]))

/-- Spin lift of S taking `(x₀,x₁,x₂,x₃)` to `(-x₀,x₂,x₁,x₃)`. -/
@[no_expose] def switch : Spin4 := (switchRotor, -switchRotor)

/-- Its positive-spin projection conjugates i to -j. -/
lemma switch_mul_i :
    switch.1 * Sp1.i = (-Sp1.j) * switch.1 := by
  ext <;> simp [switch, switchRotor, ImaginaryQuaternion.Z, ImaginaryQuaternion.Y]

lemma val_switch (x : E4) :
    SO4.val (Spin4.coverHom switch) x =
      E4.mk (-x 0) (x 2) (x 1) (x 3) := by
  apply E4.quat.injective
  rw [Spin4.quat_coverHom]
  rw [← Sp1.coe_inv, Sp1.coe_inv_inv, mul_inv_eq_iff_eq_mul₀ (Sp1.coe_ne_zero _)]
  ext <;> simp [switch, switchRotor] <;> ring

end Yamabe.Localization.InitialSolution.Canonical

end

end OAI
