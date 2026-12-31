module

public import OAI.NumberTheory.Langlands.Ram.High

/-!
# Herbrand substitution for measures
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

open Set MeasureTheory

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

theorem map_volume_phi :
    volume.map (phi K L) =
      volume.withDensity (fun r ↦ (ramIndex K L : ENNReal) / upperSize K L r) := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have h (a b : ℝ) : (volume.map (phi K L)) (Ioc a b) =
      ENNReal.ofReal (psi K L b - psi K L a) := by
    rw [Measure.map_apply (phi K L).continuous.measurable measurableSet_Ioc,
      OrderIso.preimage_Ioc, Real.volume_Ioc]
    rfl
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [h]
    exact ENNReal.ofReal_ne_top
  intro a b hab
  rw [h, withDensity_apply _ measurableSet_Ioc]
  have eq : ∫ r in Ioc a b, ramIndex K L * (upperSize K L r : ℝ)⁻¹ =
      psi K L b - psi K L a := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le, integral_inv_upperSize,
      mul_div_cancel₀ _ he.ne']
  rw [← eq, ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    funext r
    have hn : (0 : ℝ) < upperSize K L r := by exact_mod_cast upperSize_pos K L r
    rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  · exact ((intervalIntegrable_inv_upperSize K L a b).1).const_mul _
  · exact Eventually.of_forall (fun r ↦ mul_nonneg he.le (by positivity))

theorem map_volume_phi_pos :
    (volume.restrict (Ioi (0:ℝ))).map (phi K L) = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun r ↦ (ramIndex K L : ENNReal) / upperSize K L r) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← map_volume_phi,
    Measure.restrict_map (phi K L).continuous.measurable measurableSet_Ioi,
    OrderIso.preimage_Ioi, show (phi K L).symm 0 = 0 from psi_zero K L]

private lemma tail_aux (a : ℝ) :
    IntegrableOn (fun r ↦ 1 - (upperSize K L r : ℝ)⁻¹) (Ioi a) ∧
      ∫ r in Ioi a, 1 - (upperSize K L r : ℝ)⁻¹ =
        (psi K L a + traceLoss K L) / ramIndex K L - a := by
  obtain ⟨b,hab,hb⟩ := ((eventually_ge_atTop a).and (psi_eventually K L)).exists
  let g (r : ℝ) := (upperSize K L r : ℝ)⁻¹
  have hg : IntegrableOn g (Ioc a b) := (intervalIntegrable_inv_upperSize K L a b).1
  have hc : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc a b) := intervalIntegrable_const.1
  have hz (r) (hr : r ∈ Ioi b) : 1 - g r = 0 := by
    simp [g,(ended_iff ..).mpr hb r hr]
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hab]
    exact (hc.sub hg).union (integrableOn_zero.congr_fun (fun _ hr ↦ (hz _ hr).symm)
      measurableSet_Ioi)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Ioc a b ⊆ Ioi a from Ioc_subset_Ioi_self)]
    · rw [integral_sub hc hg, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_const, ← intervalIntegral.integral_of_le hab]
      unfold g
      rw [integral_inv_upperSize,hb,smul_eq_mul]
      have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
      field_simp
      ring
    · exact fun _ hr ↦ hz _ (lt_of_not_ge fun h ↦ hr.2 ⟨hr.1,h⟩)

lemma integrableOn_exterior (a : ℝ) :
    IntegrableOn (fun r ↦ 1 - (upperSize K L r : ℝ)⁻¹) (Ioi a) :=
  (tail_aux K L a).1

theorem integral_exterior (a : ℝ) :
    ∫ r in Ioi a, 1 - (upperSize K L r : ℝ)⁻¹ =
      (psi K L a + traceLoss K L) / ramIndex K L - a :=
  (tail_aux K L a).2

theorem integral_different :
    ∫ r in Ioi (-1), 1 - (upperSize K L r : ℝ)⁻¹ =
      diffExp K L / (ramIndex K L : ℝ) := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hd : (diffExp K L : ℝ) + 1 = traceLoss K L + (ramIndex K L : ℝ) := by
    exact_mod_cast diffExp_add_one K L
  rw [integral_exterior, psi_of_nonpos K L (show (-1 : ℝ) ≤ 0 by norm_num)]
  field_simp
  linarith

end OAI.NumberTheory.Langlands.Ram
