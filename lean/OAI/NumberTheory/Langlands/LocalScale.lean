module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.MatrixGroupScale

import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Modulus of a local field as Jacobian

The local modulus (absolute value raised to the absolute degree) is the
Jacobian of multiplication on additive Haar measure. Thus all the previous
matrix and vector scaling results apply unconditionally.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric IsLocalRing
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsAddHaarMeasure μ]

lemma addHaar_closedBall_one [IsUltrametricDist K] :
    μ (closedBall 0 1) = resCard K * μ (ball 0 1) := by
  choose s hs using (residue_surjective (R := integers K))
  let B (a : resField K) := (· + -(s a : K)) ⁻¹' ball 0 1
  have hB {x a} : x ∈ B a ↔ ‖x - (s a : K)‖ < 1 := by
    simp only [B, Set.mem_preimage, mem_ball, dist_zero_right, sub_eq_add_neg]
  have sub {x a} (hx : x ∈ B a) : x ∈ integers K := by
    have h : x - (s a : K) ∈ integers K := (hB.mp hx).le
    simpa using add_mem h (s a).property
  have mem (x : integers K) (a) : (x : K) ∈ B a ↔ residue _ x = a := by
    rw [hB, show (x : K) - (s a : K) = ((x - s a : integers K) : K) from rfl,
      ← integers.mem_maximalIdeal, ← residue_eq_zero_iff,
      map_sub, hs, sub_eq_zero]
  have eq : closedBall 0 1 = ⋃ a, B a := by
    ext x
    rw [mem_closedBall, dist_zero_right, Set.mem_iUnion]
    exact ⟨fun hx ↦ ⟨_, (mem ⟨x, hx⟩ _).mpr rfl⟩, fun ⟨_, ha⟩ ↦ sub ha⟩
  rw [eq, measure_iUnion]
  · let := Fintype.ofFinite (resField K)
    simp only [B, measure_preimage_add_right, tsum_fintype]
    simp [resCard, Nat.card_eq_fintype_card]
  · intro a b hab
    exact Set.disjoint_left.mpr fun x ha hb ↦
      hab (((mem ⟨x, sub ha⟩ a).mp ha).symm.trans ((mem ⟨x, sub ha⟩ b).mp hb))
  · exact fun _ ↦ measurableSet_ball.preimage (measurable_id.add_const _)

private lemma addHaar_real_unif [IsUltrametricDist K] :
    μ.real (closedBall 0 ‖(uniformizer K : K)‖) =
      (resCard K : ℝ)⁻¹ * μ.real (closedBall 0 1) := by
  have e : closedBall (0 : K) ‖(uniformizer K : K)‖ = ball 0 1 := by
    ext x
    rw [mem_closedBall, mem_ball, dist_zero_right, ← ord_pos, ← ord_le_ord,
      ord_uniformizer]
    cases ord K x
    · simp
    · rw [← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      omega
  have hc : 0 < (resCard K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (one_lt_resCard K)
  rw [e, measureReal_def, measureReal_def, addHaar_closedBall_one, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, inv_mul_cancel_left₀ hc.ne']

theorem jacobian_local (x : Kˣ) :
    HasJacobian μ μ (fun y ↦ (x : K) * y) (uvol x) := by
  obtain ⟨δ, -, hj⟩ := exists_jacobian_add_action μ (fun a y ↦ (a : Kˣ).val * y)
    ((Units.continuous_val.comp continuous_fst).mul continuous_snd)
    (fun _ ↦ mul_add _) (fun _ ↦ one_mul _) (fun _ _ _ ↦ mul_assoc ..)
  suffices (δ x : ℝ) = uvol x by rw [← this]; exact hj x
  have hb (a : Kˣ) :
      μ.real (closedBall 0 ‖(a : K)‖) = δ a * μ.real (closedBall 0 1) := by
    have e : (fun y ↦ (a : K) * y) '' closedBall 0 1 = closedBall 0 ‖(a : K)‖ :=
      smul_unitClosedBall (a : K)
    rw [← e, measureReal_def, measureReal_def, (hj a).image, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hj a).pos.le]
  have hp : 0 < μ.real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
      ((isCompact_closedBall ..).measure_lt_top).ne
  apply mul_right_cancel₀ hp.ne'
  rw [← hb, MGL.uvol_eq_modulus]
  rcases LocalFld.normalized (K := K) with h|⟨h, -⟩
  · let := archAlgebra K
    have : FiniteDimensional ℝ K := FiniteDimensional.of_locallyCompactSpace ℝ
    rw [addHaar_real_closedBall' μ _ (norm_nonneg _), coe_modulus, absDegree_eq_real_finrank]
  · have he : (δ (uniformizer K) : ℝ) = (resCard K : ℝ)⁻¹ :=
      mul_right_cancel₀ hp.ne' ((hb _).symm.trans (addHaar_real_unif μ))
    have hr : ‖(x : K)‖ = ‖((uniformizer K ^ ordInt (x : K) : Kˣ) : K)‖ := by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow]
      exact (isUnif_uniformizer K).norm_eq_zpow x.ne_zero
    rw [hr, hb, map_zpow, NNReal.coe_zpow, he, coe_modulus_eq_zpow x.ne_zero, zpow_neg,
      inv_zpow]

instance {K : Type} [NontriviallyNormedField K] [LocalFld K] : IsUnitVol K where
  jacobian μ h x := by
    have := h.haar
    exact jacobian_local μ x

lemma jacobian_local_mul {x : K} (hx : x ≠ 0) :
    HasJacobian μ μ (x * ·) (modulus K x) :=
  jacobian_local μ (Units.mk0 x hx)

lemma addHaar_map_mul {x : K} (hx : x ≠ 0) :
    μ.map (x * ·) = (modulus K x)⁻¹ • μ := by
  simpa only [Real.toNNReal_coe] using (jacobian_local_mul μ hx).map_eq

open scoped Pointwise

lemma addHaar_modulus (x : K) (S : Set K) :
    μ (x • S) = (modulus K x : ℝ≥0∞) * μ S := by
  change μ ((x * ·) '' S) = _
  rcases eq_or_ne x 0 with rfl|hx
  · rcases S.eq_empty_or_nonempty with rfl|h
    · simp
    · simp [h.image_const]
  · simpa only [ENNReal.ofReal_coe_nnreal] using (jacobian_local_mul μ hx).image S

lemma addHaar_closedBall_norm (x : K) :
    μ (closedBall 0 ‖x‖) = (modulus K x : ℝ≥0∞) * μ (closedBall 0 1) := by
  rw [← smul_unitClosedBall, addHaar_modulus]

end OAI.NumberTheory.Langlands
