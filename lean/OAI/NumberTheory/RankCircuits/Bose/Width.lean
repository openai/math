module

public import OAI.NumberTheory.RankCircuits.Bose.Echo
public import OAI.NumberTheory.RankCircuits.GWidth

/-!
# From Bose prices to Gaussian width

Compare scores −1 and −2 on a flat. Difference reads off width
from dyadic growth, and also equals integral of clipped support
against homogeneous momentum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open Chip Momentum MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def ridge (o : E) (s : Finset E) (k : E) :=
  ⨆ x : s, ⟪(x:E)-o,k⟫

variable {o : E} {s : Finset E}

private lemma ridge_le (ho : o ∈ s) (k : E) (r : ℝ) :
    ridge o s k ≤ r ↔ ∀ x ∈ s, ⟪x-o,k⟫ ≤ r := by
  let : Nonempty s := ⟨⟨_,ho⟩⟩
  simp [ridge, ciSup_le_iff (Set.finite_range _).bddAbove]

private lemma ridge_nn (ho : o ∈ s) (k : E) : 0 ≤ ridge o s k := by
  simpa using (ridge_le ho k _).mp le_rfl o ho

private lemma ridge_smul (ho : o ∈ s) (k : E) {a : ℝ} (ha : 0 < a) :
    ridge o s (a • k) = a * ridge o s k := by
  apply eq_of_forall_ge_iff
  intro r
  rw [ridge_le ho, ← le_div_iff₀' ha,ridge_le ho]
  simp_rw [real_inner_smul_right,le_div_iff₀' ha]

private def cap (x : ℝ) : ℝ := max (x-1) 0 - max (x-2) 0

private lemma cap_small (x : ℝ) : |cap x| ≤ 1 := by
  rw [cap,abs_le]
  constructor <;> grind

private lemma cap_nonneg (x : ℝ) : 0 ≤ cap x :=
  sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

private def row0 (o : E) : Pair E := ⟨o,0⟩

private def probes (s : Finset E) (a : ℝ) : Finset (Pair E) :=
  s.image (fun x => ⟨x,-a⟩)

private lemma probes_gain (ho : o ∈ s) (a : ℝ) (k : E) :
    gain (row0 o) (probes s a) k = max (ridge o s k-a) 0 := by
  apply eq_of_forall_ge_iff
  intro r
  rw [gain_le_iff,max_le_iff,and_comm,sub_le_iff_le_add,ridge_le ho]
  simp [row0,probes,← sub_eq_add_neg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma probes_good (o : E) (s : Finset E) {a : ℝ} (ha : 0 < a) :
    Good (row0 o) (probes s a) := by simp [Good,row0,probes,ha]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma ridge_meas (o : E) (s : Finset E) : Measurable (ridge o s) := by
  unfold ridge
  fun_prop

private lemma ridge_integrable (ho : o ∈ s) :
    Integrable (ridge o s) (stdGaussian E) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : s => ‖(x:E)-o‖)).bddAbove
  refine (IsGaussian.integrable_id.norm.const_mul C).mono'
    (ridge_meas o s).aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (ridge_nn ho k),ridge_le ho]
  intro x hx
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨⟨x,hx⟩,rfl⟩) (norm_nonneg _))

private lemma ridge_gwidth (ho : o ∈ s) :
    Real.sqrt (2 * Real.pi) * (∫ k, ridge o s k ∂stdGaussian E) = gwidth s := by
  have e k : (⨆ x : s, ⟪(x:E),k⟫) = ridge o s k + ⟪o,k⟫ := by
    let : Nonempty s := ⟨⟨_,ho⟩⟩
    apply eq_of_forall_ge_iff
    intro r
    rw [ciSup_le_iff (Set.finite_range _).bddAbove,← le_sub_iff_add_le, ridge_le ho]
    simp [inner_sub_left]
  have hi : Integrable (fun x => x) (stdGaussian E) := IsGaussian.integrable_id
  unfold gwidth
  simp_rw [e]
  rw [integral_add (ridge_integrable ho) (hi.const_inner o),integral_inner hi o,
    integral_id_stdGaussian,inner_zero_right,add_zero]

open Set


private lemma ridge_tail (ho : o ∈ s) {a : ℝ} (ha : 0 < a) :
    Λ E {k | a < ridge o s k} = ENNReal.ofReal (gwidth s / a) := by
  have hm := measurableSet_lt (measurable_const (a:=a)) (ridge_meas o s)
  have hn : {k | a < ridge o s k} ⊆ {(0:E)}ᶜ := by
    rintro k hk (e : k = 0)
    subst k
    exact ha.not_ge ((show a < ridge o s 0 from hk).le.trans
      ((ridge_le ho _ _).mpr (by simp)))
  rw [Λ,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hn,
    Measure.map_apply (by fun_prop) hm,
    Measure.prod_apply (hm.preimage (by fun_prop))]
  have eq : gwidth s / a = ∫ k, scaleInv a * ridge o s k ∂stdGaussian E := by
    rw [← ridge_gwidth ho,integral_const_mul]
    unfold scaleInv
    ring
  rw [eq,ofReal_integral_eq_lintegral_ofReal
    ((ridge_integrable ho).const_mul _)
    (.of_forall fun k => mul_nonneg (scaleInv_pos ha).le (ridge_nn ho _))]
  apply lintegral_congr_ae
  refine .of_forall (fun k => ?_)
  beta_reduce
  rw [Measure.restrict_apply ((hm.preimage (by fun_prop)).preimage (by fun_prop))]

  have interval : volume (Ioo (0:ℝ) (scaleInv a * ridge o s k)) = _ :=
    (Real.volume_Ioo).trans (congrArg ENNReal.ofReal (sub_zero _))
  rw [← interval]
  congr 1
  ext r
  change (a < ridge o s (scaleInv r • k) ∧ 0 < r) ↔ 0 < r ∧ r < scaleInv a * ridge o s k
  rw [and_comm]
  refine and_congr_right fun hr => ?_
  rw [ridge_smul ho k (scaleInv_pos hr)]
  unfold scaleInv
  field_simp


private lemma integral_cap (ho : o ∈ s)
    (hi : Integrable (fun k => cap (ridge o s k)) (Λ E)) :
    (∫ k, cap (ridge o s k) ∂Λ E) = gwidth s * Real.log 2 := by
  have hg : 0 ≤ gwidth s := by
    rw [← ridge_gwidth ho]
    exact mul_nonneg (by positivity) (integral_nonneg (ridge_nn ho))
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun _ => cap_nonneg _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self) ?_]
  · trans ∫ x in Ioo (0:ℝ) 1, gwidth s * (1/(1+x))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have e : {k | x < cap (ridge o s k)} = {k | 1+x < ridge o s k} := by
        obtain ⟨a,b⟩ := hx
        ext k
        simp only [mem_ofPred_eq,cap]
        grind
      have hp : 0 < 1+x := add_pos zero_lt_one hx.1
      simp only [measureReal_def,e,ridge_tail ho hp,ENNReal.toReal_ofReal (div_nonneg hg hp.le)]
      ring

    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1,
        integral_one_div]
      · norm_num
      · norm_num [uIcc]
  · intro x hx
    have hx' : 1 ≤ x := le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
    have e : {k | x < cap (ridge o s k)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ => not_lt.mpr (((le_abs_self _).trans (cap_small _)).trans hx')
    rw [e]; simp

variable {ι : Type*} {K S : Type} [Field K]

lemma Air.width_of_doubling (hd : Doubling S K) (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) := by
  obtain ⟨o,ho⟩ := hs
  let w i := A.width i (s.image (A.site i))
  let f a i T := thermal (A.price i) (A.site i) T (row0 o) (probes s a)
  have hf a (ha : 0 < a) : A.Echo (f a) w (fun k => max (ridge o s k - a) 0) := by
    have he : sites (row0 o) (probes s a) = s := by
      simp [sites,row0,probes,Finset.image_image,Function.comp_def,ho]
    simpa only [w,he,show gain (row0 o) (probes s a) = _ from funext (probes_gain ho a)]
      using A.echo hd (probes_good o s ha)

  have hh : A.Echo (f 1 - f 2) (w-w) (fun k => cap (ridge o s k)) :=
    (hf _ zero_lt_one).sub (hf _ zero_lt_two)
  have hb := fun k => cap_small (ridge o s k)
  have hi := (hh.defect_bound hb 1 zero_lt_one).1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  suffices h : Tendsto (fun i => w i * Real.log 2) A.u (𝓝 (gwidth s * Real.log 2)) by
    simpa only [mul_div_cancel_right₀ _ hl] using h.div_const (Real.log 2)
  obtain ⟨c,hc⟩ := (hf _ zero_lt_two).doubles
  rw [← integral_cap ho hi]
  apply hh.pin ⟨_,hb⟩ c
  intro T hT
  refine .of_forall fun i => ?_
  have e : f 1 i T = f 2 i (2*T) := by
    have e : (-1:ℝ)/T = (-2)/(2*T) := by field_simp
    simp [f,thermal,probes,row0,Finset.image_image,Function.comp_def,billPair,e]
  change |f 1 i T - _ - _| ≤ _
  rw [e]
  exact hc i T hT
