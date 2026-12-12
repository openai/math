module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Logistic

/-!
# Gaussian limit of a logistic tail

Conditioning the radial logistic law on a large first coordinate gives a Gaussian call limit
in the transverse coordinate, including at zero limiting variance. Extracting the first
coefficient of the partition function reduces `SwitchLimit` to `SectorBounds`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Logistic

def scale (a : ℝ) := √(a+1)

def inflate (a : ℝ) (w : Space) : Space :=
  (a + X w, scale a • w.2)

def scaled (a : ℝ) (w : Space) :=
  rexp a * (a+1) * pdf (inflate a w)

local instance spaceHaar : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma inflate_integral {a : ℝ} (ha : 0 ≤ a) (f : Space → ℝ) :
    ∫ w, f w = (a+1) * ∫ w, f (inflate a w) := by
  let M : Space →ₗ[ℝ] Space := LinearMap.id.prodMap (scale a • LinearMap.id)
  have hs : 0 < scale a := by unfold scale; positivity
  have hd : M.det = a+1 := by
    simp [M, LinearMap.det_prodMap, LinearMap.det_smul, scale, sq_sqrt (by positivity : 0 ≤ a+1)]
  have he : MeasurableEmbedding M := by
    apply M.continuous_of_finiteDimensional.measurableEmbedding
    rintro ⟨x,z⟩ ⟨y,w⟩
    change (x, scale a • z) = (y, scale a • w) → _
    simp only [Prod.mk.injEq]
    exact fun h => ⟨h.1, smul_right_injective _ hs.ne' h.2⟩
  have e (w) : inflate a w = (a,0) + M w := by simp [inflate, M, X]
  simp_rw [e]
  rw [← he.integral_map (fun w => f ((a,0) + w)),
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hd]; positivity),
    hd, integral_smul_measure, integral_add_left_eq_self, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel_left₀ (by positivity)]

def region := {w | 0 < X w}

lemma region_meas : MeasurableSet region := measurableSet_lt measurable_const continuous_X.measurable

lemma scaled_integral {a : ℝ} (ha : 0 ≤ a) (f : Space → ℝ) :
    ∫ w in region, scaled a w * f (inflate a w) = rexp a * increment a f := by
  have m : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [← integral_indicator region_meas, increment, ← integral_indicator m, integral_law,
    inflate_integral ha (fun w => pdf w * _), ← mul_assoc, ← integral_const_mul]
  congr 1; ext w
  by_cases h : 0 < w.1
  · simp [region, scaled, inflate, X, h, mul_assoc]
  · simp [region, inflate, X, h]

def error (a v s g : ℝ) :=
  ∫ w in region, scaled a w * (put v s w - g)

lemma error_eq {a : ℝ} (ha : 0 ≤ a) (v s g : ℝ) :
    error a (v*scale a) s g =
      rexp a * (increment a (put v s) - tail a * g) := by
  have e (w) : put (v*scale a) s w = put v s (inflate a w) := by
    simp [put, inflate, Y, mul_assoc]
  simp only [error,e]
  rw [scaled_integral ha (fun w => put v s w - g), ← increment_const]
  unfold increment
  rw [integral_sub (intPut ..).integrableOn (integrable_const _)]

lemma radius_sq {a : ℝ} (ha : 0 ≤ a) (w : Space) :
    radius (inflate a w)^2 = (a+X w)^2 + (a+1)*‖w.2‖^2 := by
  simp only [radius, radiusAt, inflate, X, norm_smul]
  rw [sq_sqrt (by positivity), mul_pow, Real.norm_eq_abs, sq_abs, scale,
    sq_sqrt (by positivity)]

lemma radius_lower {a : ℝ} (ha : 0 ≤ a) {w} (hw : w ∈ region) :
    a ≤ radius (inflate a w) ∧ a-1+‖w‖ ≤ radius (inflate a w) := by
  change 0 < X w at hw
  have hr : a + X w ≤ radius (inflate a w) := le_of_abs_le (left_le ..)
  refine ⟨by linarith, ?_⟩
  change a - 1 + max |X w| ‖w.2‖ ≤ _
  rw [abs_of_pos hw, add_max]
  apply max_le (by linarith)
  by_cases h : ‖w.2‖ ≤ 1
  · linarith
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [radius_sq ha]
  nlinarith [mul_nonneg ha (sq_nonneg (‖w.2‖-1))]

lemma scaled_le {a} (ha : 0 ≤ a) {w} (hw : w ∈ region) :
    ‖scaled a w‖ ≤ rexp (1-‖w‖) := by
  obtain ⟨h₁,h₂⟩ := radius_lower ha hw
  unfold scaled
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pdf_nonneg _)), mul_assoc]
  calc
    _ ≤ rexp a * ((1+radius (inflate a w)) * pdf (inflate a w)) := by
      gcongr _ * (?_ * _)
      · exact pdf_nonneg _
      · linarith
    _ ≤ rexp a * rexp (-radius (inflate a w)) :=
      mul_le_mul_of_nonneg_left (radial_le' _ (radiusAt_nonneg ..)) (exp_nonneg _)
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

lemma radius_ratio_limit (w : Space) :
    Tendsto (fun a => radius (inflate a w)/(a+1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun a : ℝ => a+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h : Tendsto (fun a => √((1+(X w-1)/(a+1))^2+‖w.2‖^2/(a+1))) atTop (𝓝 1) := by
    simpa using! ((((tendsto_const_nhds.div_atTop ht (a := X w-1)).const_add 1).pow 2).add
      ((tendsto_const_nhds (x := ‖w.2‖^2)).div_atTop ht)).sqrt
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [← sqrt_sq (show 0 ≤ radius (inflate a w)/(a+1) from
    div_nonneg (radiusAt_nonneg ..) (by positivity)), div_pow, radius_sq ha.le]
  congr 1
  field_simp
  ring

lemma radius_limit {w} (hw : w ∈ region) :
    Tendsto (fun a => radius (inflate a w)-a) atTop (𝓝 (X w+‖w.2‖^2/2)) := by
  have ht : Tendsto (fun a : ℝ => a+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hz := ((tendsto_const_nhds (x := X w-1)).div_atTop ht).const_add 1
  rw [show (2 : ℝ) = 1+(1+0) by norm_num]
  refine (((tendsto_const_nhds (x := ‖w.2‖^2)).div
    ((radius_ratio_limit w).add hz) (by norm_num)).const_add _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hx : 0 < X w := hw
  have hr := (radius_lower ha.le hw).1
  dsimp
  rw [show 1+(X w-1)/(a+1) = (a+X w)/(a+1) by field_simp; ring, ← add_div]
  have hp : 0 < radius (inflate a w) := ha.trans_le hr
  field_simp
  linear_combination - (radius_sq ha.le w)

def limitPdf (w : Space) := rexp (-(X w+‖w.2‖^2/2)) / (2*π)

lemma scaled_limit {w} (hw : w ∈ region) :
    Tendsto (fun a => scaled a w) atTop (𝓝 (limitPdf w)) := by
  let r := fun a => radius (inflate a w)
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha using (radius_lower ha hw).1
  have hz : Tendsto (fun a => rexp (-r a)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ht
  have h := ((((Real.continuous_exp.tendsto _).comp (radius_limit hw).neg).mul (hz.const_sub 1)).div
    ((((hz.const_add 1).pow 3).mul_const (2*π)).mul (radius_ratio_limit w))
    (by positivity))
  simp only [sub_zero, add_zero, one_pow, one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hr : 0 < radius (inflate a w) := ha.trans_le (radius_lower ha.le hw).1
  simp only [Pi.div_apply, Function.comp_apply, r, scaled, pdf, radial]
  rw [neg_sub, sub_eq_add_neg, exp_add]
  field_simp

lemma limit_centered (σ s : ℝ) :
    ∫ w in region, limitPdf w * (put σ s w - gaussianCall σ s) = 0 := by
  let f := gaussianPDFReal 0 1
  let g := fun y => f y * (max 0 (σ*y-s) - gaussianCall σ s)
  have hg : ∫ y, g y = 0 := by
    change ∫ y, gaussianPDFReal 0 1 y • (max 0 (σ*y-s) - gaussianCall σ s) = 0
    rw [← integral_gaussianReal_eq_integral_smul (by simp),
      integral_sub (gint_call ..) (integrable_const _)]
    simp [gaussianCall]
  have hz : ∫ z : ℂ, g z.re * f z.im = 0 :=
    (Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => g p.1 * f p.2)).trans (by
      rw [Measure.volume_eq_prod, integral_prod_mul, hg, zero_mul])
  let j := (Ioi 0).indicator (fun x => rexp (-x))
  rw [← integral_indicator region_meas]
  calc
    _ = ∫ w : Space, j w.1 * (g w.2.re * f w.2.im) := by
      congr 1; ext w
      by_cases h : 0 < w.1
      · simp [region, limitPdf, X, Y, put, j, g, h, f, gaussianPDFReal,
          Complex.sq_norm, Complex.normSq_apply]
        rw [show -((w.2.re*w.2.re + w.2.im*w.2.im)/2) =
              -w.2.re^2/2 + -w.2.im^2/2 by ring, exp_add, exp_add]
        field_simp
        rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
        ring
      · simp [region, j, X, h]
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod_mul j (fun z : ℂ => g z.re * f z.im), hz, mul_zero]

lemma dominated {a} (ha : 0 ≤ a) {w} (hw : w ∈ region) {v K : ℝ} (hv : |v| ≤ K) (s g : ℝ) :
    ‖scaled a w * (put v s w - g)‖ ≤
      ((2*K + |s| + |g|) * rexp 1) * rexp (-(1/2)*‖w‖) := by
  have hK := (abs_nonneg v).trans hv
  have he : 1 ≤ rexp (‖w‖/2) := one_le_exp (by positivity)
  have hp : put v s w ≤ 2*K*rexp (‖w‖/2) + |s| * rexp (‖w‖/2) := by
    apply max_le (by positivity)
    rw [sub_eq_add_neg, mul_comm 2, mul_assoc]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      gcongr
      calc
        _ ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans (le_max_right ..)
        _ ≤ _ := by linarith [add_one_le_exp (‖w‖/2)]
    · exact (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) he)
  rw [norm_mul]
  have hp' : ‖put v s w - g‖ ≤ (2*K + |s| + |g|)*rexp (‖w‖/2) := by
    apply (norm_sub_le ..).trans
    rw [Real.norm_of_nonneg (show 0 ≤ put v s w from le_max_left ..), add_mul, add_mul]
    exact add_le_add hp (le_mul_of_one_le_right (abs_nonneg _) he)
  apply (mul_le_mul (scaled_le ha hw) hp' (norm_nonneg _) (exp_nonneg _)).trans
  rw [mul_left_comm, ← exp_add, mul_assoc _ (rexp 1), ← exp_add]
  exact le_of_eq (by ring_nf)

lemma error_limit_aux {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 σ)) (ht : σ ≠ 0 → Tendsto a l atTop) :
    Tendsto (fun i => error (a i) (v i) s (gaussianCall σ s)) l (𝓝 0) := by
  rw [← limit_centered σ s]
  unfold error
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => ((2*(|σ|+1)+|s|+|gaussianCall σ s|) * rexp 1)*rexp (-(1/2)*‖w‖))
  · unfold scaled inflate put X Y
    exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ha, hv.abs.eventually (gt_mem_nhds (show |σ| < |σ|+1 by linarith))]
      with i ha' hv'
    filter_upwards [ae_restrict_mem region_meas] with w hw using dominated ha' hw (le_of_lt hv') s _
  · exact ((intExpNorm Space (by norm_num)).const_mul _).restrict
  · filter_upwards [ae_restrict_mem region_meas] with w hw
    have hp : Tendsto (fun i => put (v i) s w - gaussianCall σ s) l (𝓝 (put σ s w - gaussianCall σ s)) :=
      (tendsto_const_nhds.max ((hv.mul_const _).sub_const _)).sub_const _
    by_cases h : σ ≠ 0
    · exact ((scaled_limit hw).comp (ht h)).mul hp
    · have e : put σ s w - gaussianCall σ s = 0 := by
        simp [not_ne_iff.mp h, put, gaussianCall]
      rw [e] at hp ⊢
      rw [mul_zero]
      simp_rw [mul_comm (scaled _ _)]
      exact hp.zero_mul_isBoundedUnder_le ⟨_, eventually_map.mpr (ha.mono fun i hi => scaled_le hi hw)⟩

lemma error_limit {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 σ)) (ht : σ ≠ 0 → Tendsto a l atTop) :
    Tendsto (fun i => error (a i) (v i) s (gaussianCall σ s)) l (𝓝 0) := by
  obtain ⟨m,_,hm,hm₀,hmt⟩ : ∃ m : Filter ℝ, m.IsCountablyGenerated ∧ Tendsto a l m ∧
      (∀ᶠ x in m, 0 ≤ x) ∧ (σ ≠ 0 → m ≤ atTop) := by
    by_cases h : σ ≠ 0
    · exact ⟨atTop, inferInstance, ht h, eventually_ge_atTop _, fun _ => le_rfl⟩
    · exact ⟨𝓟 (Ici 0), inferInstance, tendsto_principal.mpr ha,
        eventually_principal.mpr (fun _ h => h), fun hh => (h hh).elim⟩
  have hm' := (error_limit_aux s (tendsto_fst.eventually hm₀) tendsto_snd
    (fun h => tendsto_fst.mono_right (hmt h))).comp (hm.prodMk hv)
  exact hm'

lemma scale_diverges {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ}
    (hv : Tendsto v l (𝓝 0)) (h : Tendsto (fun i => v i*scale (a i)) l (𝓝 σ))
    (hσ : σ ≠ 0) : Tendsto a l atTop := by
  apply tendsto_atTop.2
  intro b
  have hp : 0 < |σ|/2 := by positivity
  have hv' : Tendsto (fun i => |v i| * scale b) l (𝓝 0) := by
    simpa using hv.abs.mul_const (scale b)
  filter_upwards [hv'.eventually (gt_mem_nhds hp),
    h.abs.eventually (lt_mem_nhds (show |σ|/2 < |σ| by linarith))] with i hi hj
  change _ < _ at hi hj
  contrapose! hi
  refine le_of_lt (lt_of_lt_of_le hj ?_)
  unfold scale
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  gcongr

lemma tail_pos (a) : 0 < tail a := by unfold tail; positivity

lemma tendsto_put {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 0)) (h : Tendsto (fun i => v i*scale (a i)) l (𝓝 σ)) :
    Tendsto (fun i => increment (a i) (put (v i) s) / tail (a i)) l (𝓝 (gaussianCall σ s)) := by
  have hz := error_limit s ha h (scale_diverges hv h)
  have hb : IsBoundedUnder (· ≤ ·) l ((fun x => ‖x‖) ∘ (fun i => 1+rexp (-a i))) := by
    refine ⟨2, eventually_map.mpr ?_⟩
    filter_upwards [ha] with i hi
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    linarith [show rexp (-a i) ≤ 1 by simpa]
  have hl := (hz.zero_mul_isBoundedUnder_le hb).add_const (gaussianCall σ s)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [ha] with i hi
  rw [error_eq hi]
  unfold tail
  rw [exp_neg]
  field_simp
  ring

lemma tendsto_iterated {ι : Type} {l : Filter ι} {f : ι × ℝ → ℝ} {g : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (hf : ∀ i, Tendsto (fun h => f (i,h)) atTop (𝓝 (g i))) :
    Tendsto f (l.curry atTop) (𝓝 x) := by
  intro s hs
  obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp hs
  rw [mem_map, mem_curry_iff]
  filter_upwards [hg.eventually (ho.mem_nhds hx)] with i hi
  exact (hf i).eventually (mem_of_superset (ho.mem_nhds hi) hu)

lemma excess_limit {ι : Type} {l : Filter ι}
    {a t u b : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    (hb : Tendsto b l (𝓝 0))
    (h : Tendsto (fun i => (u i-t i)*scale (a i)) l (𝓝 σ)) :
    Tendsto (fun p : ι × ℝ =>
      excess (t p.1) (u p.1) s p.2 (a p.1) (b p.1) / tail (a p.1))
      (l.curry atTop) (𝓝 (gaussianCall σ s)) := by
  have hi := (tendsto_put s ha (by simpa using! hu.sub ht) h).add hb
  rw [add_zero] at hi
  apply tendsto_iterated hi
  intro i
  have hx := (tendsto_excess (t i) (u i) s (a i) (b i)).div_const (tail (a i))
  rw [add_div, mul_div_cancel_left₀ _ (tail_pos _).ne'] at hx
  exact hx

end Logistic

open Logistic

/-! ### Scalar extraction

A tower of sector prices `p(k)` at height h, bounded below
by h log binomial; compare its log partition at activities
μ/d to the baseline (for that lower bound). If the difference
is asymptotic to G times the baseline expected k for fixed μ,
then p(1) - h log d tends to G.

This is the univariate first-activation extraction step of the
cold-wire argument. We can use positivity rather than a complex
analytic estimate.
-/

namespace Partition

variable {d : ℕ}

def strike (d : ℕ) (μ : ℝ) := Real.log d - Real.log μ
def q (d : ℕ) (μ : ℝ) := 1+μ/d

def mass (d : ℕ) (μ : ℝ) := (d:ℝ)*tail (strike d μ)

def base (d : ℕ) (h μ : ℝ) := (d:ℝ)*(h * Real.log (1+rexp (-strike d μ)))

def logZ (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  h * Real.log (∑ k, rexp ((p k + (-h * strike d μ) * (k:ℕ))/h))

def gap (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  (logZ p h μ - base d h μ) / mass d μ

def coeff (p : Fin (d+1) → ℝ) (h : ℝ) (k : Fin (d+1)) :=
  h * (rexp (p k/h) - d.choose k) / (d:ℝ)^k.val

def activation (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  (∑ k, coeff p h k * μ^k.val) / μ / (q d μ)^(d-1)

lemma strike_nonneg (hd : 0 < d) {μ : ℝ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    0 ≤ strike d μ :=
  sub_nonneg.mpr (Real.log_le_log hμ.1 (hμ.2.trans (by exact_mod_cast hd)))

lemma strike_exp (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) :
    rexp (-strike d μ) = μ/d := by
  rw [strike, neg_sub, exp_sub, exp_log hμ, exp_log (by positivity)]

lemma q_one (d) {μ : ℝ} (hμ : 0 < μ) : 1 ≤ q d μ :=
  le_add_of_nonneg_right (by positivity)

lemma q_pow_bound (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) :
    q d μ ^ (d-1) ≤ rexp μ := by
  calc
    _ ≤ q d μ ^ d := pow_le_pow_right₀ (q_one d hμ) (by omega)
    _ ≤ rexp (μ/d) ^ d :=
      pow_le_pow_left₀ (zero_le_one.trans (q_one d hμ))
        (by rw [q, add_comm]; exact add_one_le_exp _) _
    _ = _ := by rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

lemma mass_pos (hd : 0 < d) (μ : ℝ) : 0 < mass d μ :=
  mul_pos (by positivity) (tail_pos _)

lemma mass_eq (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) : mass d μ = μ/q d μ := by
  rw [mass, tail, strike_exp hd hμ, q, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

lemma mass_le (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) : mass d μ ≤ μ := by
  rw [mass_eq hd hμ]
  exact div_le_self hμ.le (q_one d hμ)

lemma mass_lower (hd : 0 < d) {μ : ℝ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    μ/2 ≤ mass d μ := by
  rw [mass_eq hd hμ.1]
  apply div_le_div_of_nonneg_left hμ.1.le (zero_lt_one.trans_le (q_one d hμ.1))
  have : μ/d ≤ μ := div_le_self hμ.1.le (by exact_mod_cast hd)
  unfold q; linarith [hμ.2]

lemma binomial (d) (μ : ℝ) :
    q d μ ^ d = ∑ k : Fin (d+1), (d.choose k : ℝ) * (μ/d)^k.val := by
  rw [q, add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

lemma summation (hd : 0 < d) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (p : Fin (d+1) → ℝ) :
    (∑ k, coeff p h k * μ^k.val) =
      h * (rexp (logZ p h μ/h) - q d μ ^ d) := by
  rw [logZ, mul_div_cancel_left₀ _ hh.ne', exp_log (by positivity), binomial,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff, show (p k + (-h * strike d μ)*(k:ℕ))/h =
      p k/h + (k:ℕ)*(-strike d μ) by field_simp,
    exp_add, exp_nat_mul, strike_exp hd hμ, div_pow]
  ring

def bump (t x : ℝ) := t * (rexp (x/t) - 1)

lemma bump_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x ≤ bump t x ∧ bump t x ≤ x * rexp (x/t) := by
  rw [bump, ← div_le_iff₀' ht, ← le_div_iff₀' ht, mul_div_right_comm]
  generalize x/t = y
  refine ⟨by linarith [add_one_le_exp y], ?_⟩
  have h := add_one_le_exp (-y)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  linarith

lemma bump_limit {ι : Type} {l : Filter ι} {t x : ι → ℝ} {G : ℝ}
    (ht : Tendsto t l atTop) :
    Tendsto (fun i => bump (t i) (x i)) l (𝓝 G) ↔ Tendsto x l (𝓝 G) := by
  have hp := ht.eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    have he : Tendsto (fun i => rexp (x i / t i)) l (𝓝 1) := by
      have hz := (h.div_atTop ht).add_const 1
      rw [zero_add] at hz
      refine hz.congr' ?_
      filter_upwards [hp] with i hi
      rw [bump, mul_div_cancel_left₀ _ hi.ne', sub_add_cancel]
    have hw := h.div he one_ne_zero
    rw [div_one] at hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hw h
      (hp.mono fun i hi => (div_le_iff₀ (exp_pos _)).mpr (bump_bounds hi _).2)
      (hp.mono fun i hi => (bump_bounds hi _).1)
  · intro h
    have he := h.mul ((Real.continuous_exp.tendsto _).comp (h.div_atTop ht))
    rw [exp_zero, mul_one] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h he
      (hp.mono fun i hi => (bump_bounds hi _).1)
      (hp.mono fun i hi => (bump_bounds hi _).2)

lemma activation_eq (hd : 0 < d) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (p : Fin (d+1) → ℝ) :
    activation p h μ = bump (h/mass d μ) (gap p h μ) := by
  have hq := zero_lt_one.trans_le (q_one d hμ)
  have hb : rexp (base d h μ / h) = q d μ ^ d := by
    rw [base, strike_exp hd hμ, ← q, mul_div_assoc, mul_div_cancel_left₀ _ hh.ne',
      exp_nat_mul, exp_log hq]
  rw [activation, summation hd hh hμ, bump, gap,
    div_div_div_cancel_right₀ (mass_pos hd μ).ne', sub_div, exp_sub, hb,
    mass_eq hd hμ, show q d μ ^ d = q d μ ^ (d-1) * q d μ from by
      rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp

def first (d : ℕ) : Fin (d+1) := 1

lemma first_val (hd : 0 < d) : (first d).val = 1 :=
  by cases d with
     | zero => omega
     | succ d => simp [first]

lemma coeff_first (hd : 0 < d) {h : ℝ} (hh : 0 < h) (p : Fin (d+1) → ℝ) :
    coeff p h (first d) = bump h (p (first d) - h * Real.log d) := by
  rw [coeff, first_val hd, Nat.choose_one_right, pow_one, bump, sub_div,
    mul_div_cancel_left₀ _ hh.ne', exp_sub, exp_log (by positivity)]
  field_simp

structure Lower (p : Fin (d+1) → ℝ) (h : ℝ) : Prop where
  zero : p 0 = 0
  price (k : Fin (d+1)) : h * Real.log (d.choose k) ≤ p k

lemma coeff_nonneg {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ} (hp : Lower p h) (k) :
    0 ≤ coeff p h k := by
  have hc : 0 < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k.val ≤ d)
  unfold coeff
  exact div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr
    ((Real.log_le_iff_le_exp hc).mp ((le_div_iff₀' hh).mpr (hp.price k))))) (by positivity)

lemma sum_le_activation (hd : 0 < d) {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ}
    (hp : Lower p h) {μ} (hμ : 0 < μ) :
    (∑ k, coeff p h k * μ^k.val) / μ ≤ activation p h μ * rexp μ := by
  have hq : 0 < q d μ ^ (d-1) := pow_pos (zero_lt_one.trans_le (q_one d hμ)) _
  have ha : 0 ≤ activation p h μ :=
    div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (coeff_nonneg hh hp _) (by positivity)) hμ.le) hq.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q_pow_bound hd hμ) ha)
  rw [activation, div_mul_cancel₀ _ hq.ne']

lemma coeff_sandwich (hd : 0 < d) {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ}
    (hp : Lower p h) {μ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    activation p h μ - activation p h 1 * rexp 1 * μ ≤ coeff p h (first d) ∧
    coeff p h (first d) ≤ activation p h μ * rexp μ := by
  obtain ⟨hμ,hμ'⟩ := hμ
  have cn := coeff_nonneg hh hp
  constructor
  · rw [sub_le_iff_le_add]
    have hz : coeff p h 0 = 0 := by simp [coeff,hp.zero]
    have hb := sum_le_activation hd hh hp zero_lt_one
    simp only [one_pow, mul_one, div_one] at hb
    calc
      _ ≤ (∑ k, coeff p h k * μ^k.val) / μ :=
        div_le_self (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (cn _) (by positivity))
          hμ.le) (one_le_pow₀ (q_one d hμ))
      _ ≤ ∑ k, ((if k = first d then coeff p h k else 0) + coeff p h k * μ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases e : k = first d
        · subst k
          rw [ite_eq_left rfl, first_val hd, pow_one, mul_div_cancel_right₀ _ hμ.ne']
          exact le_add_of_nonneg_right (mul_nonneg (cn _) hμ.le)
        rw [ite_eq_right e, zero_add]
        by_cases hk : k = 0
        · simp [hk,hz]
        have k2 : 2 ≤ k.val := by have : (0 : Fin (d+1)).val = 0 := rfl; have := first_val hd; omega
        rw [div_le_iff₀ hμ, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ.le hμ' k2) (cn _)
      _ ≤ _ := by
        simp [Finset.sum_add_distrib, ← Finset.sum_mul]
        gcongr
  · refine le_trans ?_ (sum_le_activation hd hh hp hμ)
    rw [le_div_iff₀ hμ]
    simpa [first_val hd] using
      (Finset.single_le_sum (f := fun k => coeff p h k * μ^k.val)
        (fun k _ => mul_nonneg (cn k) (by positivity)) (Finset.mem_univ (first d)))

lemma extract {ι : Type} {l : Filter ι} {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) {h : ι → ℝ} (hh : Tendsto h l atTop)
    (p : ∀ i, Fin (d i + 1) → ℝ) (hp : ∀ᶠ i in l, Lower (p i) (h i)) {G : ℝ}
    (hg : ∀ μ ∈ Ioc (0:ℝ) 1, Tendsto (fun i => gap (p i) (h i) μ) l (𝓝 G)) :
    Tendsto (fun i => p i (first (d i)) - h i * Real.log (d i)) l (𝓝 G) := by
  have hh' := hh.eventually (eventually_gt_atTop 0)
  have ha (μ) (hμ : μ ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun i => activation (p i) (h i) μ) l (𝓝 G) := by
    have ht : Tendsto (fun i => h i / mass (d i) μ) l atTop := by
      refine tendsto_atTop_mono' _ ?_ hh
      filter_upwards [hh'] with i hi
      rw [le_div_iff₀ (mass_pos (hd i) μ)]
      exact mul_le_of_le_one_right hi.le ((mass_le (hd i) hμ.1).trans hμ.2)
    refine ((bump_limit ht).mpr (hg μ hμ)).congr' ?_
    filter_upwards [hh'] with i hi using (activation_eq (hd i) hi hμ.1 _).symm
  apply (bump_limit hh).mp
  rw [tendsto_order]
  constructor
  · intro x hx
    have hz : Tendsto (fun μ => G-G*rexp 1*μ) (𝓝[>] 0) (𝓝 G) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (((continuous_id'.tendsto (0:ℝ)).const_mul (G*rexp 1)).const_sub G))
    obtain ⟨μ,hμ,ht⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (hz.eventually (lt_mem_nhds hx))).exists
    have hl := (ha μ hμ).sub (((ha 1 ⟨zero_lt_one,le_rfl⟩).mul_const (rexp 1)).mul_const μ)
    filter_upwards [hh', hp, hl.eventually (lt_mem_nhds ht)] with i hi hpi hli
    rw [← coeff_first (hd i) hi]
    exact lt_of_lt_of_le hli (coeff_sandwich (hd i) hi hpi hμ).1
  · intro x hx
    have hz : Tendsto (fun μ => G*rexp μ) (𝓝[>] 0) (𝓝 G) := by
      simpa using! tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuous_exp.tendsto 0).const_mul G)
    obtain ⟨μ,hμ,ht⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (hz.eventually (gt_mem_nhds hx))).exists
    filter_upwards [hh', hp, ((ha μ hμ).mul_const (rexp μ)).eventually (gt_mem_nhds ht)]
      with i hi hpi hui
    rw [← coeff_first (hd i) hi]
    exact lt_of_le_of_lt (coeff_sandwich (hd i) hi hpi hμ).2 hui

/-- width slack. -/
def slack (t u : ℝ) := |t|+|u|

lemma slack_nn (t u) : 0 ≤ slack t u := add_nonneg (abs_nonneg _) (abs_nonneg _)

structure Compare (p : Fin (d+1) → ℝ) (h t u s C : ℝ) : Prop extends Lower p h where
  lower (μ) :
    d * excess t u s h (strike d μ) (-slack t u) - C * slack t u ≤ logZ p h μ - base d h μ
  upper (μ) :
    logZ p h μ - base d h μ ≤ d * excess t u s h (strike d μ) (slack t u) + C * slack t u

lemma mass_div (hd : 0 < d) (μ x : ℝ) :
    (d*x)/mass d μ = x/tail (strike d μ) :=
  mul_div_mul_left _ _ (by positivity)

variable {ι : Type} {l : Filter ι}

lemma compare_limit {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (p : ∀ i, ℝ → Fin (d i + 1) → ℝ)
    {t u : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    {σ s C : ℝ}
    (hv : ∀ μ ∈ Ioc (0:ℝ) 1,
      Tendsto (fun i => (u i-t i)*scale (strike (d i) μ)) l (𝓝 σ))
    (hp : ∀ i h, 0 < h → Compare (p i h) h (t i) (u i) s C) :
    Tendsto (fun z : ι × ℝ =>
      p z.1 z.2 (first (d z.1)) - z.2 * Real.log (d z.1))
      (l.curry atTop) (𝓝 (gaussianCall σ s)) := by
  have hh : Tendsto Prod.snd (l.curry (atTop : Filter ℝ)) atTop :=
    tendsto_snd.mono_left curry_le_prod
  have hh' := hh.eventually (eventually_gt_atTop 0)
  refine extract (d := fun z : ι × ℝ => d z.1) (fun z => hd z.1) hh (fun z => p z.1 z.2)
    (hh'.mono fun z hz => (hp _ _ hz).toLower) ?_
  intro μ hμ
  have hs : Tendsto (fun i => slack (t i) (u i)) l (𝓝 0) := by
    simpa [slack] using! ht.abs.add hu.abs
  have he : Tendsto (fun z : ι × ℝ => C*slack (t z.1) (u z.1)/mass (d z.1) μ)
      (l.curry atTop) (𝓝 0) := by
    refine Tendsto.comp (g := fun i => C*slack (t i) (u i)/mass (d i) μ) ?_
      (tendsto_fst.mono_left curry_le_prod)
    simp only [div_eq_mul_inv]
    have h0 := hs.const_mul C
    rw [mul_zero] at h0
    apply h0.zero_mul_isBoundedUnder_le
    refine ⟨(μ/2)⁻¹, eventually_map.mpr (Eventually.of_forall fun i => ?_)⟩
    rw [Function.comp_apply, Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos (hd i) μ).le)]
    exact inv_anti₀ (half_pos hμ.1) (mass_lower (hd i) hμ)
  have ha : ∀ᶠ i in l, 0 ≤ strike (d i) μ :=
    Eventually.of_forall fun i => strike_nonneg (hd i) hμ
  have hl := (excess_limit s ha ht hu
    (b := fun i => -slack (t i) (u i)) (by simpa using! hs.neg) (hv μ hμ)).sub he
  have hu' := (excess_limit s ha ht hu hs (hv μ hμ)).add he
  rw [sub_zero] at hl
  rw [add_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu' ?_ ?_
  · filter_upwards [hh'] with z hz
    rw [gap, ← mass_div (hd z.1), ← sub_div]
    exact div_le_div_of_nonneg_right ((hp _ _ hz).lower μ) (mass_pos (hd _) _).le
  · filter_upwards [hh'] with z hz
    rw [gap, ← mass_div (hd z.1), ← add_div]
    exact div_le_div_of_nonneg_right ((hp _ _ hz).upper μ) (mass_pos (hd _) _).le

def SectorBounds (C : ℝ) : Prop :=
  ∀ {v : Profile}, v.Tight → Conic v →
  ∀ (X : Type) [Fintype X] [Nonempty X] (side : Side) (h t u s : ℝ),
  ∃ p : Fin (Fintype.card X + 1) → ℝ,
    0 < h → Compare p h t u s C ∧
    p (first _) = switchCost v X side h t u s

lemma switchLimit_of_sectorBounds {C} (hc : SectorBounds C) : SwitchLimit := by
  intro ι l v hv hv' X _ _ side r t u c T U s hr hr0 hvol ht hu
  choose p hp using fun i h => hc (hv i) (hv' i) (X i) side h (r i*t i) (r i*u i) s
  let d := fun i => Fintype.card (X i)
  have hd : ∀ i, 0 < d i := fun i => Fintype.card_pos
  have hσ (μ) (_ : μ ∈ Ioc (0:ℝ) 1) : Tendsto
      (fun i => (r i*u i-r i*t i)*scale (strike (d i) μ)) l
      (𝓝 ((U-T)*√c)) := by
    have hs : Tendsto (fun i => (r i)^2 * (strike (d i) μ + 1)) l (𝓝 c) := by
      simp_rw [strike, mul_add, mul_sub]
      simpa using! (hvol.sub ((hr0.pow 2).mul_const (Real.log μ))).add ((hr0.pow 2).mul_const 1)
    refine ((hu.sub ht).mul hs.sqrt).congr' ?_
    filter_upwards [hr] with i hi
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hi.le, scale]
    ring
  refine (compare_limit hd p (t := fun i => r i * t i) (u := fun i => r i * u i)
    (by simpa using! hr0.mul ht) (by simpa using! hr0.mul hu) hσ
    (fun i h hh => (hp i h hh).1)).congr' ?_
  have hh : Tendsto Prod.snd (l.curry (atTop : Filter ℝ)) atTop :=
    tendsto_snd.mono_left curry_le_prod
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with z hz
  exact congrArg (· - z.2 * Real.log (d z.1)) (hp _ _ hz).2

end Partition

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
