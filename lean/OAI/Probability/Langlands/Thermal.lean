module

public import OAI.Probability.Langlands.CappedBasic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Limits for capped laws

* Continuity of the thermal moment under call convergence, a mass bound
  and a common cap. No sequence assumption. Uses finite hinge approximation.
* Lower large-deviation bound from thermal moment growth along ultrafilter.
-/

public section

noncomputable section

namespace OAI.Probability.Langlands

open _root_.MeasureTheory Filter Set Real
open scoped Topology

variable {μ ν : Measure ℝ} {a b c d : ℝ}

section Limit

variable {ι : Type*} {l : Filter ι} {νs : ι → Measure ℝ}

private theorem approx (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hμ : Capped μ) (hc : ∀ i, Capped (νs i))
    (h : ∀ x, Tendsto (fun i => callPayoff (νs i) x) l (𝓝 (callPayoff μ x))) (n : ℕ) :
    ∃ f : ℝ → ℝ,
      (∀ x, exp (x/d) ≤ (n+1 : ℝ)*ε → ‖exp (x/d) - f x‖ ≤ 2*ε) ∧
      (∀ x, (n+1 : ℝ)*ε ≤ exp (x/d) → f x = n*ε) ∧
      (∀ ν, Capped ν → Integrable f ν) ∧
      Tendsto (fun i => ∫ x, f x ∂(νs i)) l (𝓝 (∫ x, f x ∂μ)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_, by simp, fun _ _ => integrable_zero .., by simp [tendsto_const_nhds]⟩
    intro x hx
    simp only [Nat.cast_zero, zero_add, one_mul] at hx
    rw [sub_zero, norm_of_nonneg (exp_pos _).le]
    linarith
  | succ n ih =>
    obtain ⟨f,hf,hflat,hint,hlim⟩ := ih
    push_cast
    obtain ⟨a,ha⟩ : ∃ a, exp (a/d) = ((n:ℝ)+1)*ε :=
      ⟨log (((n:ℝ)+1)*ε) * d, by rw [mul_div_cancel_right₀ _ hd.ne', exp_log (by positivity)]⟩
    obtain ⟨b,hb⟩ : ∃ b, exp (b/d) = ((n:ℝ)+1+1)*ε :=
      ⟨log (((n:ℝ)+1+1)*ε) * d, by rw [mul_div_cancel_right₀ _ hd.ne', exp_log (by positivity)]⟩
    have hab : a < b := by
      rw [← div_lt_div_iff_of_pos_right hd, ← exp_lt_exp, ha, hb]
      linarith
    let r := ε / (b - a)
    have hr : 0 < r := div_pos hε (by linarith)
    have hr' : r * (b - a) = ε := div_mul_cancel₀ _ (by linarith)
    let g x := r * (max (x-a) 0 - max (x-b) 0)
    have ig ν (k : Capped ν) : Integrable g ν :=
      ((k.hinge a).sub (k.hinge b)).const_mul r
    refine ⟨fun x => f x + g x, ?_, ?_, fun ν k => (hint ν k).add (ig ν k), ?_⟩
    · intro x hx
      have hxb : x ≤ b := by
        rw [← div_le_div_iff_of_pos_right hd, ← exp_le_exp, hb]; exact hx
      dsimp only [g]
      rw [max_eq_right (sub_nonpos.mpr hxb), sub_zero]
      rcases le_total x a with hxa|hxa
      · rw [max_eq_right (sub_nonpos.mpr hxa), mul_zero, add_zero]
        apply hf
        rw [← ha]
        gcongr
      · have hx' : ((n:ℝ)+1)*ε ≤ exp (x/d) := by rw [← ha]; gcongr
        have hle : r * (x - a) ≤ ε := hr' ▸ (by gcongr)
        have hge : 0 ≤ r * (x - a) := mul_nonneg hr.le (by linarith)
        rw [max_eq_left (sub_nonneg.mpr hxa), hflat x hx', norm_eq_abs, abs_le]
        constructor <;> linarith
    · intro x hx
      have hx' : b ≤ x := by
        rw [← div_le_div_iff_of_pos_right hd, ← exp_le_exp, hb]; exact hx
      dsimp only [g]
      rw [max_eq_left (sub_nonneg.mpr (hab.le.trans hx')), max_eq_left (sub_nonneg.mpr hx'),
        hflat x (by linarith)]
      linarith
    · have eq ν (k : Capped ν) :
          (∫ x, f x + g x ∂ν) =
            (∫ x, f x ∂ν) + r * (callPayoff ν a - callPayoff ν b) := by
        rw [integral_add (hint ν k) (ig ν k)]
        unfold g
        rw [integral_const_mul, integral_sub (k.hinge a) (k.hinge b)]
        rfl
      rw [eq μ hμ]
      exact (hlim.add (((h a).sub (h b)).const_mul r)).congr (fun i => (eq _ (hc i)).symm)

/-- For capped laws, thermal moment converges under convergence of calls with
a uniform mass bound and uniform upper support bound. -/
theorem tendsto_thermalZ (hd : 0 < d) (hμ : Capped μ) (hc : ∀ i, Capped (νs i))
    (h : ∀ x, Tendsto (fun i => callPayoff (νs i) x) l (𝓝 (callPayoff μ x)))
    (hμm : μ.real univ ≤ b) (hm : ∀ i, (νs i).real univ ≤ b)
    (hμc : μ (Ioi c) = 0) (hcap : ∀ i, (νs i) (Ioi c) = 0) :
    Tendsto (fun i => thermalZ (νs i) d) l (𝓝 (thermalZ μ d)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb : 0 ≤ b := measureReal_nonneg.trans hμm
  let r := ε / (4*b+1)
  have hr : 0 < r := by unfold r; positivity
  have he : r * (4*b+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (c/d) / r)
  obtain ⟨f,hf,_,hi,hl⟩ := approx hd hr hμ hc h n
  have est ν (k : Capped ν) (km : ν.real univ ≤ b) (kc : ν (Ioi c) = 0) :
      dist (thermalZ ν d) (∫ x, f x ∂ν) ≤ 2*r*b := by
    have := k.finite
    rw [dist_eq_norm, thermalZ, ← integral_sub (k.thermalIntegrable hd) (hi ν k)]
    refine (norm_integral_le_of_norm_le_const ?_).trans
      (mul_le_mul_of_nonneg_left km (by positivity))
    filter_upwards [ioi_eq_zero_iff.mp kc] with x hx
    refine hf x ((show exp (x/d) ≤ exp (c/d) from by gcongr).trans ?_)
    linarith [(div_lt_iff₀ hr).mp hn]
  filter_upwards [Metric.tendsto_nhds.mp hl r hr] with i hi
  refine (dist_triangle4 _ (∫ x, f x ∂(νs i)) (∫ x, f x ∂μ) _).trans_lt ?_
  rw [dist_comm _ (thermalZ μ d)]
  linarith [est _ (hc i) (hm i) (hcap i), est _ hμ hμm hμc]

end Limit

section Extract

private def clipZ (μ : Measure ℝ) (d a : ℝ) : ℝ :=
  ∫ x : ℝ, exp (min x a / d) ∂μ

private theorem clipZ_int (hd : 0 < d) (h : Capped μ) (a : ℝ) :
    Integrable (fun x : ℝ => exp (min x a / d)) μ :=
  h.integrable (fun _ _ h => by gcongr) (fun _ => (exp_pos _).le)

private theorem clipZ_le (hd : 0 < d) (h : Capped μ) (a : ℝ) :
    clipZ μ d a ≤ μ.real univ * exp (a/d) := by
  have := h.finite
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono (clipZ_int hd h a) (integrable_const _) fun x =>
    exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_right ..) hd.le)

private theorem clipZ_step (hd : 0 < d) (h : Capped μ) (hab : a ≤ b) :
    clipZ μ d b ≤ clipZ μ d a + μ.real (Ioi a) * exp (b/d) := by
  have := h.finite
  rw [← sub_le_iff_le_add', clipZ, clipZ, ← integral_sub
      (clipZ_int hd h b) (clipZ_int hd h a),
    ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
  refine integral_mono ((clipZ_int hd h b).sub (clipZ_int hd h a))
    ((integrable_const _).indicator measurableSet_Ioi) ?_
  intro x
  dsimp
  rcases le_or_gt x a with hx|hx
  · rw [indicator_of_notMem (show x ∉ Ioi a from hx.not_gt), min_eq_left hx,
      min_eq_left (hx.trans hab), sub_self]
  · rw [indicator_of_mem (show x ∈ Ioi a from hx)]
    exact (sub_le_self _ (exp_pos _).le).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_right ..) hd.le))

private theorem clipZ_eq (ha : μ (Ioi a) = 0) (hab : a ≤ b) :
    clipZ μ d b = thermalZ μ d := by
  apply integral_congr_ae
  filter_upwards [ioi_eq_zero_iff.mp ha] with x hx
  rw [min_eq_left (hx.trans hab)]

/-- If the thermal moment has exponential growth at least y/d, one can
extract a tail at scaled threshold u with mass growing exponentially
at rate ≥ q, with u+dq above any z<y.

Finite mesh: from low enough (to beat the mass bound) to the uniform
scaled cap. No lower integrability and no concentration/tilt needed. -/
theorem extract_tail {ι : Type*} {l : Ultrafilter ι} {n : ι → ℝ}
    {μ : ι → Measure ℝ} {z y : ℝ}
    (hn : Tendsto n l atTop) (hd : 0 < d) (hz : z < y)
    (hc : ∀ i, Capped (μ i)) (hcap : ∀ i, μ i (Ioi (n i * c)) = 0)
    (hm : ∀ i, (μ i).real univ ≤ exp (n i * a))
    (hy : ∀ᶠ i in (l : Filter ι), exp (n i * y / d) ≤ thermalZ (μ i) d) :
    ∃ u q : ℝ, z < u + d*q ∧
      ∀ᶠ i in (l : Filter ι), exp (n i * q) ≤ (μ i).real (Ioi (n i * u)) := by
  by_contra h
  obtain ⟨x,hzx,hxy⟩ := exists_between hz
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ z < x - δ :=
    ⟨(x-z)/2, by linarith, by linarith⟩
  let v (k : ℕ) := (x - d*a) + k*δ
  have est (k : ℕ) : ∀ᶠ i in (l : Filter ι),
      clipZ (μ i) d (n i * v k) ≤ (k+1:ℝ) * exp (n i * x / d) := by
    induction k with
    | zero =>
      refine Eventually.of_forall fun i => (clipZ_le hd (hc i) _).trans ?_
      refine (mul_le_mul_of_nonneg_right (hm i) (exp_pos _).le).trans ?_
      rw [← exp_add, Nat.cast_zero, zero_add, one_mul, exp_le_exp]
      apply le_of_eq
      simp only [v, Nat.cast_zero]
      field_simp; ring
    | succ k ih =>
      let q := (x - v (k+1))/d
      have hv : v (k+1) = v k + δ := by dsimp [v]; push_cast; ring
      have hq : z < v k + d*q := by
        dsimp [q]
        rw [hv, mul_div_cancel₀ _ hd.ne']
        linarith
      have ht : ∀ᶠ i in (l : Filter ι), ¬ exp (n i * q) ≤ (μ i).real (Ioi (n i * v k)) :=
        Ultrafilter.eventually_not.mpr fun ht => h ⟨_, _, hq, ht⟩
      filter_upwards [ih,ht,hn.eventually (eventually_ge_atTop 0)] with i hi hi' hi''
      have hle : n i * v k ≤ n i * v (k+1) :=
        mul_le_mul_of_nonneg_left (by linarith) hi''
      refine (clipZ_step hd (hc i) hle).trans ?_
      refine (add_le_add hi (mul_le_mul_of_nonneg_right (le_of_not_ge hi') (exp_pos _).le)).trans ?_
      have e : n i*q + n i*v (k+1)/d = n i*x/d := by dsimp [q]; ring
      rw [← exp_add, e, Nat.cast_succ]
      exact le_of_eq (by ring)
  obtain ⟨k,hk⟩ := exists_nat_gt ((c - (x-d*a))/δ)
  have hv : c ≤ v k := by dsimp [v]; linarith [(div_lt_iff₀ hδ).mp hk]
  have ht : Tendsto (fun i => exp (n i * ((y-x)/d))) l atTop :=
    tendsto_exp_atTop.comp (hn.atTop_mul_const' (div_pos (by linarith) hd))
  suffices (∀ᶠ _ in (l : Filter ι), False) by obtain ⟨_, hf⟩ := this.exists; exact hf
  filter_upwards [est k, hy, hn.eventually (eventually_ge_atTop 0),
    ht.eventually (eventually_gt_atTop (k+1:ℝ))] with i he hy h0 ht
  change (k+1:ℝ) < exp _ at ht
  rw [clipZ_eq (hcap i) (mul_le_mul_of_nonneg_left hv h0)] at he
  have e := (div_le_iff₀ (exp_pos _)).mpr (hy.trans he)
  rw [← exp_sub, ← sub_div, ← mul_sub, mul_div_assoc] at e
  exact ht.not_ge e

end Extract

end OAI.Probability.Langlands
