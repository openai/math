module

public import OAI.NumberTheory.Langlands.Ram.HeightIntegral
public import OAI.NumberTheory.Langlands.Ram.GaloisSize
public import Mathlib.GroupTheory.Index

/-!
# Integral over the upper filtration

For nonidentity σ, recover its contact by integrating the membership
indicator divided by the group size. Summing outside any subgroup gives
the exterior index integral.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

open Set MeasureTheory
open scoped Classical

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma exists_cost {d : ℝ} (hd : 0 ≤ d) : ∃ c : ℝ, 0 ≤ c ∧ height K L c = d := by
  obtain ⟨r,hr⟩ := (psi K L).surjective (d * ramIndex K L - 1)
  have h : height K L (r+1) = d := by
    have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
    rw [height_add_one,hr,sub_add_cancel,mul_div_cancel_right₀ _ he.ne']
  refine ⟨r+1,?_,h⟩
  rwa [← (height_strictMono K L).le_iff_le,height_zero,h]

variable {K L}

/-- Per-element contact integrand. -/
@[expose] def contactDensity (σ : Gal(L/K)) (r : ℝ) : ℝ :=
  if σ ∈ upper K L r then (Nat.card (upper K L r) : ℝ)⁻¹ else 0

variable [IsGalois K L]

private lemma endpoint (σ : Gal(L/K)) {s : Set ℝ} (hs : MeasurableSet s)
    (hs' : s ⊆ Ioi (-1)) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ r, -1 < r →
      (r ∈ s ∧ ↑(height K L (r+1)) ≤ contact σ ↔ height K L (r+1) ≤ d)) :
    IntegrableOn (contactDensity σ) s ∧ ∫ r in s, contactDensity σ r = d := by
  obtain ⟨c,hc,rfl⟩ := exists_cost K L hd
  let t := Ioc (-1) (c-1)
  have ht : MeasurableSet t := measurableSet_Ioc
  have k (r) : r ∈ s ∧ σ ∈ upper K L r ↔ r ∈ t := by
    rcases lt_or_ge (-1) r with hr|hr
    · have e := mem_upper_cost K L σ (c := r+1) (by linarith)
      rw [add_sub_cancel_right] at e
      rw [e,h r hr,(height_strictMono K L).le_iff_le]
      exact (and_iff_right hr).symm.trans (and_congr_right' le_sub_iff_add_le.symm)
    · exact iff_of_false (fun a ↦ hr.not_gt (hs' a.1)) (fun a ↦ hr.not_gt a.1)
  have sub : t ⊆ s := fun _ hr ↦ ((k _).mpr hr).1
  have eq : EqOn (contactDensity σ) (fun r ↦ (upperSize K L r : ℝ)⁻¹) t := by
    intro r hr
    rw [contactDensity, ite_eq_left ((k _).mpr hr).2, card_upper]
  have hz : ∀ r ∈ s \ t, contactDensity σ r = 0 := by
    intro r hr
    rw [contactDensity, ite_eq_right (fun hm ↦ hr.2 ((k _).mp ⟨hr.1,hm⟩))]
  constructor
  · rw [← union_sdiff_cancel sub]
    exact (((intervalIntegrable_inv_upperSize K L ..).1.congr_fun eq.symm ht).union
      (integrableOn_zero.congr_fun (fun r hr ↦ (hz r hr).symm) (hs.diff ht)))
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs sub hz,
      setIntegral_congr_fun ht eq, ← integral_inv_upperSize_height,
      intervalIntegral.integral_of_le (by linarith : -1 ≤ c-1)]

private lemma full {σ : Gal(L/K)} (h : σ ≠ 1) :
    IntegrableOn (contactDensity σ) (Ioi (-1)) ∧
      ∫ r in Ioi (-1), contactDensity σ r = contactR σ := by
  apply endpoint σ measurableSet_Ioi Subset.rfl (contactR_nonneg _)
  intro r hr
  rw [← WithTop.coe_le_coe (a := contactR σ), coe_contactR h]
  exact and_iff_right hr

lemma integrableOn_contactDensity {σ : Gal(L/K)} (h : σ ≠ 1) :
    IntegrableOn (contactDensity σ) (Ioi (-1)) :=
  (full h).1

theorem integral_contactDensity {σ : Gal(L/K)} (h : σ ≠ 1) :
    ∫ r in Ioi (-1), contactDensity σ r = contactR σ :=
  (full h).2

private lemma cap (σ : Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (contactDensity σ) (Ioc (-1) (c-1)) ∧
      ∫ r in Ioc (-1) (c-1), contactDensity σ r = clip (height K L c) (contact σ) := by
  apply endpoint σ measurableSet_Ioc Ioc_subset_Ioi_self
  · rw [← WithTop.coe_le_coe,coe_clip,le_min_iff,WithTop.coe_le_coe]
    exact ⟨by simpa using (height_strictMono K L).monotone hc,contact_nonneg σ⟩
  · intro r hr
    rw [← WithTop.coe_le_coe (a := clip _ _),coe_clip,le_min_iff,WithTop.coe_le_coe,
      (height_strictMono K L).le_iff_le, mem_Ioc, and_iff_right hr, le_sub_iff_add_le]

lemma integrableOn_contactDensity_cap (σ : Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (contactDensity σ) (Ioc (-1) (c-1)) :=
  (cap σ hc).1

theorem integral_contactDensity_cap (σ : Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    ∫ r in Ioc (-1) (c-1), contactDensity σ r = clip (height K L c) (contact σ) :=
  (cap σ hc).2

variable [FiniteDimensional K L]

omit [IsGalois K L] in
lemma sum_contactDensity_in (J : Subgroup Gal(L/K)) (r : ℝ) :
    ∑ σ : J, contactDensity σ.val r = (J.relIndex (upper K L r) : ℝ)⁻¹ := by
  unfold contactDensity
  generalize upper K L r = U
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  let V := J.subgroupOf U
  let e : {σ : J // σ.val ∈ U} ≃ V := {
    toFun := fun σ ↦ ⟨⟨σ.val.val,σ.prop⟩,σ.val.prop⟩
    invFun := fun σ ↦ ⟨⟨σ.val.val,σ.prop⟩,σ.val.prop⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  have hn : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  rw [Nat.card_congr e, ← V.card_mul_index, Nat.cast_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hn.ne',one_mul]
  rfl

omit [IsGalois K L] in
lemma sum_contactDensity (r : ℝ) : ∑ σ : Gal(L/K), contactDensity σ r = 1 := by
  unfold contactDensity
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have hn : (0 : ℝ) < Nat.card (upper K L r) := by exact_mod_cast Nat.card_pos
  exact mul_inv_cancel₀ hn.ne'

omit [IsGalois K L] in
lemma sum_contactDensity_out (J : Subgroup Gal(L/K)) (r : ℝ) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ J}, contactDensity σ.val r =
      1 - (J.relIndex (upper K L r) : ℝ)⁻¹ := by
  rw [eq_sub_iff_add_eq, ← sum_contactDensity_in, add_comm]
  exact (Fintype.sum_subtype_add_sum_subtype (· ∈ J) (fun σ ↦ contactDensity σ r)).trans
    (sum_contactDensity r)

private lemma outside_ne {G : Type} [Group G] (J : Subgroup G)
    (σ : {σ : G // σ ∉ J}) : σ.val ≠ 1 :=
  fun e ↦ σ.prop (e.symm ▸ J.one_mem)

lemma integrableOn_out (J : Subgroup Gal(L/K)) :
    IntegrableOn (fun r ↦ 1 - (J.relIndex (upper K L r) : ℝ)⁻¹) (Ioi (-1)) := by
  simp_rw [← sum_contactDensity_out]
  exact integrable_finsetSum _ (fun σ _ ↦ integrableOn_contactDensity (outside_ne J σ))

theorem sum_contactR_out (J : Subgroup Gal(L/K)) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ J}, contactR σ.val =
      ∫ r in Ioi (-1), 1 - (J.relIndex (upper K L r) : ℝ)⁻¹ := by
  simp_rw [← sum_contactDensity_out]
  rw [integral_finsetSum _ (fun σ _ ↦ integrableOn_contactDensity (outside_ne J σ))]
  exact Finset.sum_congr rfl fun σ _ ↦ (integral_contactDensity (outside_ne J σ)).symm

theorem sum_clip_out (J : Subgroup Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ J}, clip (height K L c) (contact σ.val) =
      ∫ r in Ioc (-1) (c-1), 1 - (J.relIndex (upper K L r) : ℝ)⁻¹ := by
  simp_rw [← sum_contactDensity_out]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun σ _ ↦ (integral_contactDensity_cap σ.val hc).symm
  · exact fun σ _ ↦ integrableOn_contactDensity_cap σ.val hc

theorem sum_clip_in (J : Subgroup Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ : J, clip (height K L c) (contact σ.val) =
      ∫ r in Ioc (-1) (c-1), (J.relIndex (upper K L r) : ℝ)⁻¹ := by
  simp_rw [← sum_contactDensity_in]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun σ _ ↦ (integral_contactDensity_cap σ.val hc).symm
  · exact fun σ _ ↦ integrableOn_contactDensity_cap σ.val hc

end OAI.NumberTheory.Langlands.Ram
