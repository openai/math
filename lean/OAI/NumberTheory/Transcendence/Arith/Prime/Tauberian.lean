module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A Tauberian lemma by Fourier testing

We will already have a Chebyshev bound, so use an elementary version
for bounded functions `f`. If the Laplace transform extends continuously
to the closed right half-plane, convolutions against kernels with compact
Fourier support (and some regularity) tend to zero. Use a nonnegative
kernel and the slow decrease hypothesis to conclude.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap

/-! ### Kernel -/

structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t

theorem kernel : Nonempty Pair := by
  obtain ⟨b, _, bp, bc, br, b0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : ℝ)) univ_mem
  have cp := bp.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bc)
  have hp : HasCompactSupport (⇑h) := cp
  have hh (x) : h x = b x := rfl
  let j := fun x => h (-x)
  have jp : HasCompactSupport j := hp.comp_homeomorph (Homeomorph.neg ℝ)
  have jc : Continuous j := h.continuous.comp continuous_neg
  have ji : Integrable j := jc.integrable_of_hasCompactSupport jp
  have fj (t) : 𝓕 j t = conj (𝓕 (⇑h) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self, ← integral_conj]
    simp [j, hh, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  let K (t) := ‖(𝓕 h) t‖ ^ 2
  have nn t : 0 ≤ K t := sq_nonneg _
  have hi : Integrable K := ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)

  refine ⟨K, convolution (⇑h) j (ContinuousLinearMap.mul ℂ ℂ) volume, nn, hi, ?_,
    jp.continuous_convolution_right _ h.integrable.locallyIntegrable jc,
    hp.convolution _ jp, ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi nn (x := 0)
    have hb : 0 < ∫ t, b t := integral_pos_of_integrable_nonneg_nonzero bc.continuous
      (bc.continuous.integrable_of_hasCompactSupport bp)
      (fun t => (br ⟨t, rfl⟩).1) (x := 0) (by rw [b0]; simp)
    have : (𝓕 h) 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [K, this, hb.ne']
  · intro t
    rw [Real.fourier_mul_convolution_eq h.integrable ji, fj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl

/-! ### Abel limit -/

theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg)

structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t

def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)

theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop

theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]

namespace Data
include d

theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)

theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)

theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop

theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (-1)).integrable_indicator
    measurableSet_Ioi
  apply (hi.mul_const B).mono' (d.damp_meas _).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : -1 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.bound t) (Real.exp_pos (-ε*t)).le
  · simp [damp, d.neg t (by linarith), ht]

theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ) :
    𝓕 (fun t => damp f ε (x + c * t)) y =
    Complex.exp ((↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I) *
      ((|c⁻¹|:ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul,
    Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε:ℂ) * ↑(x+c*t) =
      (↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I + -z ε c y * ↑(x+c*t) by rw [this]
  unfold z
  push_cast
  have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

variable (p : Pair)

theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ) :
    ∫ t, (p.K t : ℂ) * damp f ε (x + c*t) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]

theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z 0 c y))) (-(x/c)) := by
  have hl : Tendsto (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε => (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x+c*t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this

  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c))) (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2))
          (Set.Ici 0 ×ˢ Set.univ) := d.cts.comp' (z_cts c).continuousOn fun _ hw =>
            Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x/c))) : ℂ) * Complex.I)) := by fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm

def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)

theorem tendsto_test {c : ℝ} (hc : 0 < c) :
    Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this

theorem int_test (c x : ℝ) :
    Integrable (fun t => p.K t * f (x + c*t)) := by
  refine (p.int.mul_const B).mono'
    (p.int.aestronglyMeasurable.mul (d.meas.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
  exact mul_le_mul_of_nonneg_left (d.bound _) (p.nn t)

/-! ### Unsmoothing -/

theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  let w (c t : ℝ) := if |c*t| < δ then ε else -B
  have wm c : Measurable (w c) := by
    unfold w
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hm c : AEStronglyMeasurable (fun t => p.K t * w c t) volume :=
    p.int.aestronglyMeasurable.mul (wm c).aestronglyMeasurable
  have hb c t : ‖p.K t * w c t‖ ≤ p.K t * (ε + B) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
    apply mul_le_mul_of_nonneg_left _ (p.nn t)
    unfold w
    rw [abs_le]
    split <;> constructor <;> linarith [d.Bnn]
  have ht : Tendsto (fun c => ∫ t, p.K t * w c t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t) * ε)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hm)
      (Eventually.of_forall fun c => Eventually.of_forall (hb c))
      (p.int.mul_const _)

    filter_upwards with t
    have hw : Tendsto (fun c => |c*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have tt : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tt.mul_const t).abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hδ)] with c (hc : |c*t| < δ)
    simp only [w, ite_eq_left hc]
  obtain ⟨c,hpos,hc⟩ := ((ht.eventually (lt_mem_nhds (mul_pos p.pos hε))).and self_mem_nhdsWithin).exists
  have htt : Tendsto (fun x => s * test p f c x) atTop (𝓝 0) := by
    simpa using (d.tendsto_test p hc).const_mul s
  filter_upwards [htt.eventually (gt_mem_nhds hpos)] with x hx
  by_contra! h
  apply not_le.mpr hx
  rw [test, ← integral_const_mul]
  apply integral_mono
    ((p.int.mul_const _).mono' (hm c) (Eventually.of_forall (hb c)))
    ((d.int_test p c x).const_mul _)
  intro t
  dsimp only
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (p.nn t)
  unfold w
  split
  · exact h _ (by rwa [add_sub_cancel_left])
  · apply (abs_le.mp ?_).1
    simpa [abs_mul, hs] using d.bound (x+c*t)

end Data

public theorem tendsto_of_slowDecrease
    (meas : Measurable f)
    (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) :
    Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y,hxy,hy⟩ := h₁
  obtain ⟨z,hxz,hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter MeasureTheory
open scoped Topology
open Real (log exp)

@[expose] public def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _

public theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

/-- The boundary hypothesis for bounded weight `m`. -/
@[expose] public def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))

namespace Tauberian

theorem val_primes (n : ℕ) :
    (primes n).map (Function.Embedding.subtype _) = n.primesLE := by
  ext p
  erw [Nat.mem_primesLE, Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mem_primes.mp hq, q.prop⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨p,hp'⟩,mem_primes.mpr hp,rfl⟩

theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  erw [Chebyshev.theta_eq_sum_primesLE, ← val_primes, Finset.sum_map]
  rfl

theorem card_primes (n : ℕ) : (primes n).card = n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← val_primes]
  exact (Finset.card_map _).symm

theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (by
  exact_mod_cast p.prop.pos)

def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val

structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C

namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w

theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)

theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _

theorem theta_mono : Monotone (theta m) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)

theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)

def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t

omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]

omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 := Finset.sum_eq_zero fun p hp =>
    (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]

theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le

theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le

theorem upper_nn : 0 ≤ C * log 4 := (w.g_nn 0).trans (w.g_le 0)

theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]

theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub
      (measurable_const.indicator measurableSet_Ici)

theorem slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  have : ContinuousWithinAt (fun δ => C * log 4 * (exp δ - 1)) (Set.Ioi 0) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (this.tendsto.eventually
    (gt_mem_nhds (show C * log 4 * (exp 0 - 1) < ε by simpa)))).exists
  change C * log 4 * (exp δ - 1) < ε at hh
  refine ⟨δ,hδ,fun x y hx hxy hyd => ?_⟩
  have hb : g m x ≤ g m y * exp δ := by
    rw [g, g, mul_assoc, ← Real.exp_add]
    exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (w.theta_nn _)
  simp [error, hx, hx.trans hxy]
  have h := mul_le_mul_of_nonneg_right (w.g_le y)
    (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
  linarith

def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m

theorem cut_weight (S) : Weight (cut m S) C := by
  refine ⟨fun p => ?_, fun p => ?_, w.c⟩
  · rw [cut, Set.indicator]; split
    · exact w.nn p
    · exact le_rfl
  rw [cut, Set.indicator]; split
  · exact w.bound p
  · exact w.c

def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))

omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) (a) : Integrable (ray s a) :=
  IntegrableOn.integrable_indicator
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)) measurableSet_Ici

omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) (a) :
    ∫ t, ray s a t = Complex.exp (-s * a) / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]

omit w in
theorem cut_theta (S) (t) :
    theta (cut m S) (exp t) =
    ∑ p ∈ S, if log p.val ≤ t then m p * log p.val else 0 := by

  simp only [theta, cut, Set.indicator, Finset.mem_coe, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [cutoff, and_comm]

omit w in
theorem cut_error (S) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) * error (cut m S) t =
    ∑ p ∈ S, (m p * log p.val : ℝ) * ray (s+1) (log p.val) t - ray s 0 t := by
  rw [error, g, cut_theta, Complex.ofReal_sub, mul_sub]
  congr 1
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : log p.val ≤ t
    · rw [ite_eq_left h, ray, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      rw [show -(s+1) * (t:ℂ) = -s*t + ↑(-t) by push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
      ring
    · simp [h, ray]
  · by_cases h : 0 ≤ t <;> simp [ray,h]

omit w in
theorem cut_integral (S) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t =
    (∑ p ∈ S, (m p * log p.val : ℝ) * Complex.exp (-(s+1) * log p.val)) / (s+1) - 1 / s := by
  have hp : 0 < (s+1).re := by simp; linarith
  simp_rw [cut_error]
  rw [integral_sub _ (ray_int hs _), integral_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)]
  · simp_rw [integral_const_mul, integral_ray hp, integral_ray hs, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp
  · exact integrable_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)

theorem integral_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t)
      atTop (𝓝 (∫ t : ℝ, Complex.exp (-s * t) * error m t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray s 0 t‖ * (C * log 4 + 1))
  · filter_upwards with S
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (w.cut_weight S).error_meas)
  · filter_upwards with S
    filter_upwards with t
    by_cases h : 0 ≤ t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ray,
        Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      exact mul_le_mul_of_nonneg_left ((w.cut_weight S).error_bound _) (norm_nonneg _)
    · simp [negative (lt_of_not_ge h), ray, h]
  · exact (ray_int hs _).norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
    have : theta (cut m S) (exp t) = theta m (exp t) :=
      Finset.sum_congr rfl fun p hp => by
        rw [cut, Set.indicator_of_mem (show p ∈ (S : Set Nat.Primes) from hS hp)]
    simp [error, g, this]

theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F,hF,hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
    have := hr hs
    intro e
    norm_num [e] at this
  let L (s : ℂ) := (F (s+1) - 1) / (s+1)
  refine tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative)
    ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const)
      (fun _ hs => hr hs)).sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hl := w.integral_limit hs
  simp_rw [cut_integral _ hs] at hl
  refine tendsto_nhds_unique ?_ hl
  have nz := hn hs.le
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  rw [show L s = (F (s+1) + 1/(s+1-1))/(s+1) - 1/s by
    unfold L; rw [add_sub_cancel_right]; field_simp; ring]
  exact (Tendsto.div_const (hS (s+1) (by simpa)) _).sub_const _

theorem theta_tendsto (h : Boundary m) :
    Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]

def diff (m : Nat.Primes → ℝ) (x : ℝ) :=
  (∑ p ∈ primes ⌊x⌋₊, m p) * log x - theta m x

omit w in
theorem diff_unit :
    Tendsto (fun x => diff (fun _ => 1) x / x) atTop (𝓝 0) := by
  apply Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  simp [diff, theta, card_primes, ← cheb_eq]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring

theorem diff_tendsto :
    Tendsto (fun x => diff m x / x) atTop (𝓝 0) := by
  have he (m' : Nat.Primes → ℝ) x :
      diff m' x = ∑ p ∈ primes ⌊x⌋₊, m' p * (log x - log p.val) := by
    simp [diff, theta, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp {x : ℝ} (hx : 0 ≤ x) {p} (hp : p ∈ primes ⌊x⌋₊) :
      0 ≤ log x - log p.val :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr p.prop.pos)
      ((Nat.le_floor_iff hx).mp (mem_primes.mp hp)))
  have h := diff_unit.const_mul C
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (w.nn _) (hp hx h)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he, he, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hx
    apply Finset.sum_le_sum
    intro p h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (w.bound _) (hp hx h)

end Tauberian.Weight

/-- Normalization chosen so no prior rational prime number theorem needed. -/
@[expose] public def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)

/-- Tauberian criterion for bounded nonnegative rational-prime weights. -/
public theorem Boundary.hasMean {m : Nat.Primes → ℝ} {C : ℝ} (h : Boundary m)
    (nn : ∀ p, 0 ≤ m p) (bound : ∀ p, m p ≤ C) :
    HasMean m 1 := by
  have w : Tauberian.Weight m C := ⟨nn, bound, (nn ⟨2,Nat.prime_two⟩).trans (bound _)⟩
  have hl := ((w.theta_tendsto h).add w.diff_tendsto).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Tauberian.Weight.diff, Nat.floor_natCast]
  ring

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
