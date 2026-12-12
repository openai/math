module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreMarkings
public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticPeriodRecovery
import OAI.NumberTheory.Transcendence.Groups.MatrixField
import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyComparison
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import Mathlib.Analysis.Matrix.Normed

/-!
# Elliptic recovery in Legendre charts

From analytic period/jet theory and calibration:

* supply the requisite local horizontal branches;
* deduce recovery for all local comparison branches (all markings),
  including at the ramified j values;
* can prescribe the period ratio τ (any with this j).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

open MixedTate.Elliptic UpperHalfPlane Matrix

/-- Recovery interface. The recovered information includes the
period ratio and the first two j derivatives; also the third
derivative at j = 0. -/
public structure PeriodRecovery : Prop where
  markings : ComparisonCharts
  cover {z : ℂ} : IsSmoothParameter z → ∀ τ : ℍ, jInvariant z = j τ →
    ∃ B : ComparisonBranch, z ∈ B.dom ∧ (B.comparisonMatrix z)⁻¹ 1 0 = τ * (B.comparisonMatrix z)⁻¹ 0 0
  det {z : ℂ} {M} : IsComparisonMatrix z M → ∃ q : ℚ, M.det = q * tatePeriod⁻¹
  field {z : ℂ} {M} : IsComparisonMatrix z M → ∀ τ : ℍ, jInvariant z = j τ →
    ∀ F : CF, IsAlgClosed F → tatePeriod ∈ F → z ∈ F →
    ((∀ i k, M i k ∈ F) ↔
      (τ : ℂ) ∈ F ∧ j' τ ∈ F ∧ j'' τ ∈ F ∧ (j τ = 0 → j''' τ ∈ F))

variable {z : ℂ}

/-! ## Coefficient functions -/

lemma disc : MixedTate.Elliptic.disc (g₂ z) (g₃ z) = 16 * (z*(z-1))^2 := by
  unfold MixedTate.Elliptic.disc g₂ g₃ a b
  ring

lemma inv_eq : MixedTate.Elliptic.invariant (g₂ z) (g₃ z) = jInvariant z := by
  rw [MixedTate.Elliptic.invariant, disc, jInvariant, g₂, a, div_eq_mul_inv, mul_inv]
  ring

lemma disc_ne (hz : IsSmoothParameter z) : MixedTate.Elliptic.disc (g₂ z) (g₃ z) ≠ 0 := by
  rw [disc]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz.ne)

lemma analytic₂ : AnalyticAt ℂ g₂ z := by
  unfold g₂ a; fun_prop

lemma analytic₃ : AnalyticAt ℂ g₃ z := by
  unfold g₃ b; fun_prop

lemma mem₂ (F : CF) (hz : z ∈ F) : g₂ z ∈ F := by
  rw [g₂]
  have h := map_a F.val.toRingHom (z := (⟨z,hz⟩ : F))
  exact F.mul_mem (ofNat_mem ..) (h ▸ (a (⟨z,hz⟩ : F)).prop)

lemma mem₃ (F : CF) (hz : z ∈ F) : g₃ z ∈ F := by
  rw [g₃]
  have h := map_b F.val.toRingHom (z := (⟨z,hz⟩ : F))
  exact F.mul_mem (F.neg_mem (ofNat_mem ..)) (h ▸ (b (⟨z,hz⟩ : F)).prop)

lemma deriv₂ : deriv g₂ z = 4*(2*z-1)/3 := by
  have h := hasDerivAt_id' z
  have h' := (((h.fun_pow 2).sub h).add_const 1).div_const 3
  refine (h'.const_mul 4).deriv.trans ?_
  ring

lemma deriv₃ : deriv g₃ z = 4*(2*z^2-2*z-1)/9 := by
  have h := hasDerivAt_id' z
  have h' := (((h.add_const 1).mul (h.const_sub 2)).mul
    ((h.const_mul 2).sub_const 1)).div_const 27
  refine (h'.const_mul (-4)).deriv.trans ?_
  simp only [Pi.mul_apply]
  ring

lemma connectionAt_eq :
    connectionAt z = !![(z*(z-1))⁻¹ * (1 - 2*z) * 6⁻¹, (z*(z-1))⁻¹ * (z^2-z+1) * 18⁻¹;
      -((z*(z-1))⁻¹ * 2⁻¹), -((z*(z-1))⁻¹ * (1 - 2*z) * 6⁻¹)] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [connectionAt, connection, parameterCoordinates, map_ofNat]

lemma connectionAt_transpose (hz : IsSmoothParameter z) :
    ellipticPeriodConnectionMatrix (g₂ z) (g₃ z) (deriv g₂ z) (deriv g₃ z) = (connectionAt z)ᵀ := by
  have u : (-((g₂ z)^2) * deriv g₂ z + 18 * g₃ z * deriv g₃ z) /
      (4 * MixedTate.Elliptic.disc (g₂ z) (g₃ z)) = (z*(z-1))⁻¹ * (1 - 2*z) * 6⁻¹ := by
    rw [deriv₂, deriv₃, disc]
    unfold g₂ g₃ a b
    have := hz.1; have := sub_ne_zero.mpr hz.2
    field_simp
    ring
  have v : (-18*g₃ z * deriv g₂ z + 12*g₂ z * deriv g₃ z) /
      (4 * MixedTate.Elliptic.disc (g₂ z) (g₃ z)) = (z*(z-1))⁻¹ * 2⁻¹ := by
    rw [deriv₂, deriv₃, disc]
    unfold g₂ g₃ a b
    have := hz.1; have := sub_ne_zero.mpr hz.2
    field_simp
    ring
  simp only [ellipticPeriodConnectionMatrix, connectionAt_eq, u, v]
  rw [show g₂ z * ((z*(z-1))⁻¹ * 2⁻¹) / 12 =
    (z*(z-1))⁻¹ * (z^2-z+1) * 18⁻¹ by rw [g₂, a]; ring]
  ext i k; fin_cases i <;> fin_cases k <;> rfl

/-! ## Dual differential equation -/

section
-- Adapted from `One.M.RH.Matrix`, using nonsingular inverse rather than GL.
open scoped Matrix.Norms.Operator

lemma deriv_iff {T : ℂ → Mat} {D : Mat} :
    HasDerivAt T D z ↔ ∀ i k, HasDerivAt (fun y => T y i k) (D i k) z :=
  hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

lemma deriv_inv {T : ℂ → Mat} {A : Mat} (hu : IsUnit (T z).det)
    (h : HasDerivAt T (A * T z) z) :
    HasDerivAt (fun y => (T y)⁻¹) (-((T z)⁻¹ * A)) z := by
  let m := ((isUnit_iff_isUnit_det _).mpr hu).unit
  have h' := (hasFDerivAt_ringInverse m).comp_hasDerivAt z h
  change HasDerivAt (fun y => Ring.inverse (T y))
    (-(m⁻¹.val * (A * T z) * m⁻¹.val)) z at h'
  have e : m⁻¹.val = (T z)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit m).symm
  simpa only [← nonsing_inv_eq_ringInverse, e, mul_assoc,
    mul_nonsing_inv _ hu, mul_one] using h'

lemma horizontal {T : ℂ → Mat} (hu : IsUnit (T z).det)
    (h : ∀ i k, HasDerivAt (fun y => T y i k) (((connectionAt z)ᵀ * T z) i k) z) :
    HorizontalAt (fun y => (T y)⁻¹ᵀ) z := by
  intro i k
  change HasDerivAt (fun y => (T y)⁻¹ k i) (-((connectionAt z * (T z)⁻¹ᵀ) i k)) z
  rw [← transpose_transpose (connectionAt z), ← transpose_mul, transpose_apply]
  exact deriv_iff.mp (deriv_inv hu (deriv_iff.mpr h)) k i
end

lemma isUnit_det_of_isEllipticPeriodTable {τ : ℍ} {T : Mat} (h : IsEllipticPeriodTable (g₂ z) (g₃ z) τ T) :
    IsUnit T.det := by
  rw [h.det]
  exact (isUnit_iff_ne_zero.mpr tatePeriod_ne_zero).neg

public theorem localSolutions_of_period_branches [JTheory] (pfTh : EllipticPeriodBranchTheory) : LocalSolutions := by
  intro z hz
  obtain ⟨τ, hτ⟩ := JTheory.surjective (jInvariant z)
  obtain ⟨T, -, hT⟩ := pfTh.exists_periodTable analytic₂ analytic₃ (disc_ne hz) τ
    (inv_eq.trans hτ.symm)
  refine ⟨T, ?_⟩
  filter_upwards [hT, isOpen_smoothParameters.mem_nhds hz] with y hy hgood
  obtain ⟨⟨_,h⟩,hd⟩ := hy
  rw [connectionAt_transpose hgood] at hd
  exact ⟨h.periods, horizontal (isUnit_det_of_isEllipticPeriodTable h) hd⟩

/-! ## Recovery and change of marking -/

variable (p : ComparisonMatrices)

include p in
lemma comparisonMatrix_mem_of_mem (F : CF) {M M' : Mat} (h : IsComparisonMatrix z M) (h' : IsComparisonMatrix z M')
    (hM : ∀ i k, M i k ∈ F) : ∀ i k, M' i k ∈ F := by
  obtain ⟨m,rfl⟩ := p.transitive h h'
  intro i k
  rw [Matrix.mul_apply]
  exact sum_mem fun j _ => F.mul_mem (hM i j) (F.algebraMap_mem _)

open Groups in
lemma transpose_inv_entries_mem_iff (F : CF) {T : Mat} (hu : IsUnit T.det) :
    (∀ i k, T⁻¹ᵀ i k ∈ F) ↔ ∀ i k, T i k ∈ F := by
  let m := ((isUnit_iff_isUnit_det _).mpr hu).unit
  rw [nonsing_inv_eq_ringInverse, show Ring.inverse T = _ from Ring.inverse_unit m, forall_comm]
  change (∀ i k, m⁻¹.val i k ∈ F) ↔ ∀ i k, m.val i k ∈ F
  rw [← matrixField_le_iff, ← matrixField_le_iff, matrixField_inv]

lemma det_markingChangeMatrix (m : RationalMarkingChange) : (markingChangeMatrix m).det = (m.val.det : ℂ) :=
  (Rat.castHom ℂ |>.map_det m.val).symm

public theorem periodRecovery_of_marked_charts [JTheory] (pfTh : EllipticPeriodBranchTheory)
    (s : ComparisonCharts) : PeriodRecovery := by
  have exists_periodTable {z : ℂ} (hz : IsSmoothParameter z) (τ : ℍ) (hj : jInvariant z = j τ) :
      ∃ T, IsEllipticPeriodTable (g₂ z) (g₃ z) τ T ∧ IsComparisonMatrix z T⁻¹ᵀ :=
    let ⟨_, h, _⟩ := pfTh.exists_periodTable analytic₂ analytic₃ (disc_ne hz) τ (inv_eq.trans hj)
    ⟨_, h, s.pointwise.table hz h.periods⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z hz τ hj
    obtain ⟨T,h,hT⟩ := exists_periodTable hz τ hj
    obtain ⟨B,hB,hc⟩ := s.through hT
    refine ⟨B, hB, ?_⟩
    rw [hc, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (isUnit_det_of_isEllipticPeriodTable h)]
    exact h.ratio
  · intro z M hM
    obtain ⟨τ,hτ⟩ := JTheory.surjective (jInvariant z)
    obtain ⟨T,h,hT⟩ := exists_periodTable hM.choose τ hτ.symm
    obtain ⟨m,rfl⟩ := s.pointwise.transitive hT hM
    refine ⟨-m.val.det, ?_⟩
    rw [det_mul, det_transpose, det_nonsing_inv, h.det, Ring.inverse_eq_inv',
      inv_neg, det_markingChangeMatrix, Rat.cast_neg, neg_mul, neg_mul, mul_comm]
  · intro z M hM τ hj F hF ht hz
    obtain ⟨T,h,hT⟩ := exists_periodTable hM.choose τ hj
    rw [← h.field F hF ht (mem₂ F hz) (mem₃ F hz), ← transpose_inv_entries_mem_iff F (isUnit_det_of_isEllipticPeriodTable h)]
    exact ⟨comparisonMatrix_mem_of_mem s.pointwise F hM hT, comparisonMatrix_mem_of_mem s.pointwise F hT hM⟩

/-- Every comparison branch has the marked period ratio and exact jet-field recovery. -/
public theorem periodRecovery : PeriodRecovery := by
  have : JTheory := JTheory.assemblyStep
  have : Geo.Comparison := Geo.Comparison.assembled
  have solutions := localSolutions_of_period_branches ellipticPeriodBranchTheory
  exact periodRecovery_of_marked_charts ellipticPeriodBranchTheory
    (comparisonCharts_of_period_tables solutions
      (comparisonMatrices_of_period_tables EllipticCohomologyFrame.ellipticCohomologyCalibration solutions))

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre
