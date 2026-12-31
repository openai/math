module

public import OAI.NumberTheory.Langlands.Search.ResponseDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Simplex response bounds, slicing, and exact evaluation

All index sets are finite. We use the normalized unit cube distribution and provide an
expected value recursion peeling off a variable. For a small-meter direction, an exact
identity increases the power of the target integrand by one. This gives homogeneity in
each small meter and the simplex volume formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory Set

variable {ι : Type*} [Fintype ι] (n : ℕ) (V : ι → ℝ) (a : ℝ)

private abbrev line : Measure ℝ := volume.restrict (Icc 0 1)
private abbrev cube : Measure (ι → ℝ) := volume.restrict (Icc 0 1)

private theorem cube_pi : (cube (ι := ι)) = Measure.pi fun _ => line := by
  convert Measure.restrict_pi_pi (fun _ : ι => volume) (fun _ => Icc (0:ℝ) 1) using 1
  unfold cube
  congr 1
  ext u
  simp [Pi.le_def]

private def body (u : ι → ℝ) : ℝ := max (1 - a - ∑ j, u j / V j) 0

private theorem body_cont : Continuous (body V a) := by unfold body; fun_prop

private theorem body_int : Integrable (body V a) cube :=
  (body_cont V a).continuousOn.integrableOn_compact isCompact_Icc

private theorem pow_int : Integrable (fun u => body V a u ^ (n + 1)) cube :=
  ((body_cont V a).pow _).continuousOn.integrableOn_compact isCompact_Icc

public theorem responsePow_zero : responsePow 0 V a = response V a := by
  simp [responsePow, response]

public theorem responsePow_zero_meter :
    responsePow n (0 : ι → ℝ) a = (max (1 - a) 0) ^ (n + 1) := by
  simp [responsePow, measureReal_def, Real.volume_Icc_pi]

public theorem response_nonneg : 0 ≤ response V a := integral_nonneg fun _ => le_max_right ..

public theorem response_antitone : Antitone (response V) := by
  intro x y hxy
  apply integral_mono (body_int V y) (body_int V x)
  intro u
  exact max_le_max (by linarith) le_rfl

public theorem abs_response_sub_le (W : ι → ℝ) (b : ℝ) :
    |response V a - response W b| ≤ |a - b| + ∑ j, |(V j)⁻¹ - (W j)⁻¹| := by
  change |(∫ u, body V a u ∂cube) - (∫ u, body W b u ∂cube)| ≤ _
  rw [← integral_sub (body_int V a) (body_int W b), ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := |a - b| + ∑ j, |(V j)⁻¹ - (W j)⁻¹|) ?_).trans
  · simp [measureReal_def, Real.volume_Icc_pi]
  intro u hu
  rw [Real.norm_eq_abs]
  apply (abs_max_sub_max_le_abs ..).trans
  simp only [div_eq_mul_inv]
  rw [show ∀ x y, (1-a-x)-(1-b-y) = -((a-b)+(x-y)) by intros; ring, abs_neg,
    ← Finset.sum_sub_distrib]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ u j from hu.1 j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu.2 j)

public theorem response_continuous : Continuous (response V) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [Real.dist_eq] using abs_response_sub_le V x V y

section Slice
variable [DecidableEq ι] (i : ι)

private def ins (p : ℝ × (ι → ℝ)) : ι → ℝ := Function.update p.2 i p.1

private theorem mp : MeasurePreserving (ins i) (line.prod cube) cube := by
  have hm : Measurable (ins i) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · simp [ins, h, measurable_fst]
    · simp only [ins, Function.update_of_ne h]
      fun_prop
  refine ⟨hm, ?_⟩
  rw [cube_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  let s' := Function.update s i univ
  have hp : ins i ⁻¹' univ.pi s = s i ×ˢ univ.pi s' := by
    ext ⟨x,u⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, ins, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj, s']
      · simpa [s', Function.update_of_ne hj] using h j
    · rintro ⟨h,g⟩ j
      by_cases hj : j = i
      · subst j; simpa using h
      · simpa [s', Function.update_of_ne hj] using g j
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.countable_univ) (fun j _ => hs j)),
    hp, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hone : line (s' i) = 1 := by simp [s', line]
  rw [hone, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [show s' j = _ from Function.update_of_ne (Finset.mem_erase.mp hj).1 ..]

private theorem body_ins (x : ℝ) (u : ι → ℝ) :
    body V a (ins i (x,u)) = body (Function.update V i 0) (a+x/V i) u := by
  have h : ∑ j, ins i (x,u) j / V j =
      x / V i + ∑ j, u j / Function.update V i 0 j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self, div_zero, zero_add]
    apply congrArg₂ (· + ·)
    · simp [ins]
    apply Finset.sum_congr rfl
    intro j hj
    simp [ins, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold body
  rw [h]
  ring_nf

private theorem as_prod :
    responsePow n V a = ∫ p, body V a (ins i p) ^ (n+1) ∂(line.prod cube) :=
  calc
    _ = ∫ u, body V a u ^ (n+1) ∂(Measure.map (ins i) (line.prod cube)) := by
      rw [(mp i).map_eq]; rfl
    _ = _ := integral_map (mp i).measurable.aemeasurable (by
      rw [(mp i).map_eq]
      exact (pow_int ..).aestronglyMeasurable)

private theorem prod_int :
    Integrable (fun p => body V a (ins i p) ^ (n+1)) (line.prod cube) :=
  ((mp i).integrable_comp (pow_int n V a).aestronglyMeasurable).mpr (pow_int ..)


public theorem responsePow_slice :
    responsePow n V a = ∫ x in (0:ℝ)..1, responsePow n (Function.update V i 0) (a+x/V i) := by
  rw [as_prod n V a i, integral_prod _ (prod_int ..),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp_rw [body_ins]
  rfl

public theorem response_slice :
    response V a = ∫ x in (0:ℝ)..1, response (Function.update V i 0) (a+x/V i) := by
  simpa only [responsePow_zero] using responsePow_slice 0 V a i

private theorem line_aux {b c : ℝ} (hl : b ≤ c) (hb : b ≤ 0) :
    (∫ x in b..c, (max x 0) ^ (n+1)) = (max c 0) ^ (n+2) / (n+2:ℝ) := by
  have hlo (d : ℝ) (h : b ≤ d) (hd : d ≤ 0) : (∫ x in b..d, (max x 0) ^ (n+1)) = 0 := by
    apply Eq.trans (b := ∫ _ in b..d, (0:ℝ)) _ (by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h] at hx
    simp [max_eq_right (hx.2.trans hd)]
  rcases le_total c 0 with hc|hc
  · simp [hlo c hl hc, max_eq_right hc]
  have cont : Continuous (fun x : ℝ => (max x 0) ^ (n+1)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable b 0) (cont.intervalIntegrable 0 c),
      hlo 0 hb le_rfl, zero_add, max_eq_left hc]
  have hv : ∀ x ∈ uIcc 0 c, HasDerivAt (fun t : ℝ => t^(n+2)/(n+2:ℝ))
      ((max x 0)^(n+1)) x := by
    intro x hx
    rw [uIcc_of_le hc] at hx
    rw [max_eq_left hx.1]
    convert! (hasDerivAt_pow (n+2) x).div_const (n+2:ℝ) using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv (cont.intervalIntegrable _ _)]
  simp

private theorem line_eval {b c : ℝ} (h : 0 < b) (hb : b ≤ 1) (hc : c ≤ 1) :
    (∫ x, (max (c-x/b) 0) ^ (n+1) ∂line) = b / (n+2:ℝ) * (max c 0) ^ (n+2) := by
  have hl : c - 1/b ≤ 0 :=
    sub_nonpos.mpr (hc.trans ((one_le_div h).mpr hb))
  rw [line, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_div (fun x => (max (c-x) 0) ^ (n+1)) h.ne',
      intervalIntegral.integral_comp_sub_left (fun x => (max x 0) ^ (n+1)) c,
      zero_div, sub_zero, line_aux n (sub_le_self _ (by positivity)) hl,
      smul_eq_mul]
  ring

public theorem responsePow_small (ha : 0 ≤ a) (hV : ∀ j, 0 ≤ V j)
    (hi : V i ∈ Ioc 0 1) :
    responsePow n V a = V i / (n+2:ℝ) * responsePow (n+1) (Function.update V i 0) a := by
  rw [as_prod n V a i, integral_prod_symm _ (prod_int ..), responsePow, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp_rw [body_ins, body]
  let c := 1-a-∑ j, u j / Function.update V i 0 j
  have hc : c ≤ 1 := by
    apply le_trans _ (sub_le_self _ ha)
    apply sub_le_self
    apply Finset.sum_nonneg
    intro j _
    apply div_nonneg (hu.1 j)
    by_cases hj : j = i
    · simp [hj]
    · rw [Function.update_of_ne hj]
      exact hV _
  simp_rw [show ∀ x, 1-(a+x/V i)-∑ j, u j / Function.update V i 0 j =
    c-x/V i by intros; unfold c; ring]
  exact line_eval n hi.1 hi.2 hc

/-- Linear scaling of response in any small meter. -/
public theorem response_scale_small (v : ℝ) (ha : 0 ≤ a) (hV : ∀ j, 0 ≤ V j)
    (hi : V i ∈ Ioc 0 1) (hv : v ∈ Ioc 0 1) :
    response (Function.update V i v) a = v / V i * response V a := by
  have hV' : ∀ j, 0 ≤ Function.update V i v j := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hv.1.le
    · rw [Function.update_of_ne hj]
      exact hV _
  rw [← responsePow_zero, ← responsePow_zero V,
      responsePow_small _ _ _ i ha hV' (by simpa using hv),
      responsePow_small _ _ _ i ha hV hi, Function.update_self, Function.update_idem]
  field_simp [hi.1.ne']

end Slice

public theorem responsePow_eq_support (ha : 0 ≤ a) (s : Finset ι)
    (hV : ∀ j ∈ s, V j ∈ Ioc 0 1)
    (hV0 : ∀ j ∉ s, V j = 0) :
    responsePow n V a =
      ((n+1).factorial : ℝ) / (n+1+s.card).factorial *
        (max (1-a) 0) ^ (n+1+s.card) * ∏ j ∈ s, V j := by
  classical
  induction s using Finset.induction_on generalizing n V with
  | empty =>
    have h : V = 0 := funext fun j => hV0 j (by simp)
    have hn : ((n+1).factorial : ℝ) ≠ 0 := by positivity
    simp [h, responsePow_zero_meter, hn]
  | @insert i s hi ih =>
    have hiV := hV i (by simp)
    have nn : ∀ j, 0 ≤ V j := by
      intro j
      by_cases hj : j ∈ insert i s
      · exact (hV j hj).1.le
      · rw [hV0 j hj]
    let W := Function.update V i 0
    have hw (j) (hj : j ∈ s) : W j = V j :=
      Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) ..
    have hwV (j) (hj : j ∈ s) : W j ∈ Ioc 0 1 :=
      hw j hj ▸ hV j (by simp [hj])
    have hw0 (j) (hj : j ∉ s) : W j = 0 := by
      by_cases h : j = i
      · simp [W, h]
      · simp [W, Function.update_of_ne h, hV0 j (by simp [h,hj])]
    rw [responsePow_small n V a i ha nn hiV, ih (n+1) W hwV hw0, Finset.card_insert_of_notMem hi,
      Finset.prod_congr rfl hw, Finset.prod_insert hi, Nat.factorial_succ (n+1),
      show n+1+(s.card+1) = n+1+1+s.card by omega]
    push_cast
    rw [show (n:ℝ)+1+1=n+2 by ring]
    field_simp

public theorem responsePow_eq (ha : 0 ≤ a) (hV : ∀ j, V j ∈ Ioc 0 1) :
    responsePow n V a =
      ((n+1).factorial : ℝ) / (n+1+Fintype.card ι).factorial *
        (max (1-a) 0) ^ (n+1+Fintype.card ι) * ∏ j, V j := by
  simpa only [Finset.card_univ] using
    responsePow_eq_support n V a ha Finset.univ (fun j _ => hV j) (by simp)

end OAI.NumberTheory.Langlands.Search
