module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# The ordinary projective height

Dictionary between Sharp, Mathlib height, and normalized-place API.
Also precise estimates for integer vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Real

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} (v : Place K)

lemma supNormAt_eq (x : d → K) : supNormAt v x = v.abvMax x := rfl

lemma supNormAt_nonneg (x : d → K) : 0 ≤ supNormAt v x := v.abvMax_nonneg x

@[simp] lemma supNormAt_zero : supNormAt v (0 : d → K) = 0 := v.abvMax_zero

lemma supNormAt_smul (a : K) (x : d → K) :
    supNormAt v (a • x) = v.abv a * supNormAt v x := by
  unfold supNormAt
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Real.mul_iSup_of_nonneg (v.abv.nonneg a)]

lemma supNormAt_map (i : K →+* F) (w : Place F) (x : d → K) :
    supNormAt w (fun j => i (x j)) = supNormAt (w.comap i) x := by simp [supNormAt]

section Finite
variable [Finite d]

lemma supNormAt_pos {x : d → K} (hx : x ≠ 0) : 0 < supNormAt v x :=
  v.abvMax_pos (Set.finite_range x) hx

lemma le_supNormAt (x : d → K) (j : d) : v.abv (x j) ≤ supNormAt v x :=
  v.le_abvMax (Set.finite_range x) j

lemma eventually_supNormAt {x : d → K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, supNormAt v x = 1 :=
  Place.eventually_abvMax (Set.finite_range x) hx

lemma hasFiniteSupport_log_supNormAt (x : d → K) :
    Function.HasFiniteSupport (fun v : Place K => log (supNormAt v x)) :=
  Place.hasFiniteSupport_log_abvMax (Set.finite_range x)

lemma projHt_eq_height (x : d → K) :
    projHt x = Height.logHeight x / Module.finrank ℚ K :=
  (Place.logHeight_eq x (Set.finite_range x)).symm

lemma projHt_nonneg (x : d → K) : 0 ≤ projHt x := by
  rw [projHt_eq_height]
  exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

lemma projHt_smul {a : K} (ha : a ≠ 0) (x : d → K) : projHt (a • x) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height, Height.logHeight_smul_eq_logHeight x ha]

lemma projHt_map (i : K →+* F) (x : d → K) : projHt (fun j => i (x j)) = projHt x := by
  rw [projHt_eq_height, projHt_eq_height]
  exact Place.normalized_logHeight_comp i (Set.finite_range x)

end Finite

@[simp] lemma projHt_zero : projHt (0 : d → K) = 0 := by simp [projHt]

/-! ## Primitive representatives -/

lemma castVec_ne_zero {x : d → ℤ} (hx : x ≠ 0) : (fun i => (x i : ℚ)) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨j, Int.cast_ne_zero.mpr hj⟩

open Finset
variable [Fintype d]

lemma exists_primitive_repr {x : d → ℚ} (hx : x ≠ 0) :
    ∃ (a : ℚ) (y : d → ℤ), x = a • (fun i => (y i : ℚ)) ∧ univ.gcd y = 1 := by
  have : Nonempty d := (Function.ne_iff.mp hx).nonempty
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose m hm using hb
  obtain ⟨y, hy, hy'⟩ := Finset.extract_gcd m univ_nonempty
  refine ⟨(univ.gcd m : ℤ) / (b.val : ℚ), y, ?_, hy'⟩
  funext i
  have hne : (b.val : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  specialize hm i
  rw [hy i (mem_univ _)] at hm
  simpa [zsmul_eq_mul] using hm.symm

lemma supNormAt_inf_intCast (w : NumberField.InfinitePlace K) (x : d → ℤ) :
    supNormAt (.inf w) (fun i => (x i : K)) = ‖x‖ := by
  have e (i) : (Place.inf w).abv (x i) = ‖x i‖ := w.map_intCast _
  apply le_antisymm
  · exact Real.iSup_le (fun i => (e i).le.trans (norm_le_pi_norm x i)) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (supNormAt_nonneg _ _)]
    exact fun i => (e i).ge.trans (le_supNormAt _ (fun i => (x i : K)) i)

omit [Fintype d] in
lemma supNormAt_intCast_le_one (hv : ¬v.IsInf) (x : d → ℤ) :
    supNormAt v (fun i => (x i : K)) ≤ 1 :=
  Real.iSup_le
    (fun _ => (v.isNonarchimedean hv).apply_intCast_le_one (by simp) (map_one _) v.abv.map_neg)
    zero_le_one

lemma supNormAt_finite_gcd (v : FinPlace ℚ) {x : d → ℤ} (hg : univ.gcd x = 1) :
    supNormAt (.fin v) (fun i => (x i : ℚ)) = 1 := by
  have : Nonempty d := (Finset.gcd_ne_zero_iff.mp (hg ▸ one_ne_zero)).nonempty
  have he := Place.abvMax_fin_pow v (Set.finite_range (fun i => (x i : ℚ)))
  have : v.deg = 1 := (Place.fin v).rat_deg
  rw [this, pow_one, Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one _ hg] at he
  exact he

lemma projHt_gcd {x : d → ℤ} (hg : univ.gcd x = 1) :
    projHt (fun i => (x i : ℚ)) = log ‖x‖ := by
  simp only [projHt, Place.rat_weight, one_mul]
  rw [Place.finsum_split (hasFiniteSupport_log_supNormAt _)]
  simp [supNormAt_inf_intCast, supNormAt_finite_gcd _ hg]

lemma Marks.finsum_le_sum (S : Marks K) {f : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hout : ∀ v ∉ S, f v ≤ 0) :
    ∑ᶠ v, f v ≤ ∑ v : S, f v.val := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  refine le_trans ?_ (finsum_mem_def {v | v ∈ S} f).ge
  refine finsum_le_finsum hf (S.finite_set.subset (Set.support_indicator_subset ..)) ?_
  intro v
  by_cases hv : v ∈ {v | v ∈ S}
  · rw [Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv]
    exact hout v hv

lemma exp_projHt_le_prod (S : Marks ℚ) {x : d → ℤ} (hx : x ≠ 0) :
    exp (projHt (fun i => (x i : ℚ))) ≤
      ∏ v : S, supNormAt v.val (fun i => (x i : ℚ)) := by
  simp only [projHt, Place.rat_weight, one_mul]
  refine le_trans (exp_le_exp.mpr (S.finsum_le_sum (hasFiniteSupport_log_supNormAt _) ?_)) ?_
  · intro v hv
    exact log_nonpos (supNormAt_nonneg _ _)
      (supNormAt_intCast_le_one v (fun h => hv (S.mem_of_isInf h)) _)
  · rw [exp_sum]
    exact (prod_congr rfl (fun _ _ => exp_log (supNormAt_pos _ (castVec_ne_zero hx)))).le

lemma prod_supNormAt_le_norm (S : Marks ℚ) (x : d → ℤ) :
    (∏ v : S, supNormAt v.val (fun i => (x i : ℚ))) ≤ ‖x‖ := by
  rw [S.prod, Fintype.prod_unique, Marks.inf_val, supNormAt_inf_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => supNormAt_nonneg _ _) (fun p _ =>
      supNormAt_intCast_le_one _ (Place.not_isInf_fin p.val) _))

end OAI.NumberTheory.Transcendence.CurvePeriods
