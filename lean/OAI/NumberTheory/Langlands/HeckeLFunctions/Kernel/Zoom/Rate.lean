module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Cut
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Level
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.GraphNorm
import OAI.NumberTheory.Langlands.TimeGroup.Majorant
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Criteria
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.SchattenFinite
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Cutoff estimates

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

/-! ## Uniform approximation of the regularized diagonal by transverse ones -/

section

open _root_.MeasureTheory TimeGroup FundamentalCurve _root_.Filter
open scoped _root_.Topology

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
variable {a : Shape} {θ : ℝ → TimeGroup G → ℝ} {f : TimeGroup G → ℂ}

def bit (θ : ℝ → TimeGroup G → ℝ) (f : TimeGroup G → ℂ) ε g := θ ε g • f g

def away (θ : ℝ → TimeGroup G → ℝ) (f : TimeGroup G → ℂ) ε := f - bit θ f ε

lemma bit_test (h : IsCut a θ) (tf : IsGroupTest f) ε : IsGroupTest (bit θ f ε) := by
  refine ⟨(h.smooth ε).smul tf.smooth,
    HasCompactSupport.of_support_subset_isCompact tf.hasCompactSupport ?_⟩
  exact fun z hz => subset_tsupport _ (fun e => hz (by simp [bit,e]))

lemma away_test (h : IsCut a θ) (tf : IsGroupTest f) ε : IsGroupTest (away θ f ε) := by
  have b := bit_test h tf ε
  exact ⟨tf.smooth.sub b.smooth, tf.hasCompactSupport.sub b.hasCompactSupport⟩

lemma away_germ (h : IsCut a θ) ε : away θ f ε =ᶠ[𝓝 1] 0 := by
  filter_upwards [h.germ ε] with z e
  simp [away, bit, e]

omit [Group G] [TopologicalSpace G] [IsCompactLie G] in
lemma bit_box (θ : ℝ → TimeGroup G → ℝ) {T : ℝ} (w : Nuc.Box T f) ε :
    Nuc.Box T (bit θ f ε) := by
  intro z hz
  simp [bit,w z hz]

omit [Group G] [TopologicalSpace G] [IsCompactLie G] in
lemma away_box (θ : ℝ → TimeGroup G → ℝ) {T : ℝ} (w : Nuc.Box T f) ε :
    Nuc.Box T (away θ f ε) :=
  w.sub (bit_box θ w ε)

omit [IsCompactLie G] in
private lemma bit_le (h : IsCut a θ) ε z : ‖bit θ f ε z‖ ≤ ‖f z‖ := by
  rw [bit,norm_smul,Real.norm_of_nonneg (h.bound _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.bound _ _).2

private lemma int_limit {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (i : Integrable g μ) (n : ∀ x, 0 ≤ g x) (C : ℝ) (c : 0 ≤ C) :
    Tendsto (fun ε => ∫ x, min (g x) (C*ε) ∂μ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε, 0 < ε → Integrable (fun x => min (g x) (C*ε)) μ := by
  have b ε (e : 0 < ε) x : ‖min (g x) (C*ε)‖ ≤ g x := by
    rw [Real.norm_of_nonneg (le_min (n _) (by positivity))]
    exact min_le_left ..
  have ii (ε) (e : 0 < ε) : Integrable (fun x => min (g x) (C*ε)) μ :=
    i.mono' ((i.aemeasurable.min aemeasurable_const).aestronglyMeasurable)
      (ae_of_all _ (b ε e))
  refine ⟨?_,ii⟩
  have lim x : Tendsto (fun ε => min (g x) (C*ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun ε => min (g x) (C*ε)) := by fun_prop
    simpa [min_eq_right (n x)] using (this.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  simpa using tendsto_integral_filter_of_dominated_convergence g
    (ev.mono fun ε e => (ii ε e).aestronglyMeasurable)
    (ev.mono fun ε e => ae_of_all _ (b ε e)) i (ae_of_all _ lim)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K]
    [WaveContact K]
variable [Wave.Tails K] (q : LieQuotient K)
variable {a : Shape} {θ : ℝ → TimeGroup q.G → ℝ} {f : TimeGroup q.G → ℂ}

private lemma bit_small (h : IsCut a θ) (tf : IsGroupTest f) (z : f 1 = 0)
    {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x : PlacePt K, ‖bar x (lift q (bit θ f ε))‖ < δ := by
  obtain ⟨T,w⟩ := (show Nuc.Test f from ⟨tf.smooth.continuous,tf.hasCompactSupport⟩).box
  obtain ⟨C,c,b⟩ := (h.zooming tf.smooth z).bound
  have z' : lift q f 1 = 0 := by simp [lift,z]
  obtain ⟨g,_,i,gf⟩ := (test q tf).exists_conj_majorant z'
    (ν := Wave.omega K) Wave.Tails.bound
  have n u : 0 ≤ g u := (norm_nonneg _).trans (gf 1 u)
  obtain ⟨lim,ii⟩ := int_limit i n C c
  have L : Tendsto
      (fun ε => Real.exp (T/2) * ∫ u, min (g u) (C*ε) ∂(Wave.omega K))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using lim.const_mul (Real.exp (T/2))
  filter_upwards [self_mem_nhdsWithin, b, L.eventually (gt_mem_nhds d)]
    with ε e be iδ x
  refine (uniform (ii ε e) (box q (bit_box θ w ε)) ?_ ?_ x).trans_lt iδ
  · simp [lift,bit,z]
  · exact fun r u => le_min ((bit_le h ..).trans (gf r u)) (be _)

/-- Uniform in place convergence of the regularized diagonals
(with `away_box` and `finite`, giving a fixed finite set of orbits). -/
theorem local_limit [LocalReg K] (h : IsCut a θ) (tf : IsGroupTest f) (z : f 1 = 0)
    {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x : PlacePt K,
      dist (bar x (lift q (away θ f ε))) (bar x (lift q f)) < δ := by
  filter_upwards [bit_small q h tf z d] with ε b x
  have e := bar_sub (test q tf) (test q (bit_test h tf ε)) 1 x
  rw [one_smul, one_mul] at e
  change dist (bar x (lift q f - lift q (bit θ f ε))) _ < _
  rw [dist_comm, dist_eq_norm, e, sub_sub_cancel]
  exact b x

end

/-! ## Closing the cutoff estimates -/

section

open TimeGroup FundamentalCurve Schatten Nuc CompactlySupported _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped ENNReal NNReal

/-- Big O as in kern:cutoff. -/
def Small (q : ℝ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ᶠ ε in 𝓝[>] 0, q ε ≤ C * ENNReal.ofReal (ε * Real.log ε⁻¹)

lemma Small.of_le {p q} (h : Small q) (c : ℝ≥0)
    (le : ∀ ε, p ε ≤ c * q ε) : Small p := by
  obtain ⟨C,h⟩ := h
  refine ⟨c * C, ?_⟩
  filter_upwards [h] with ε hε
  rw [ENNReal.coe_mul, mul_assoc]
  exact (le _).trans (mul_le_mul_right hε _)

lemma Small.add {p q} (hp : Small p) (hq : Small q) : Small (fun ε => p ε + q ε) := by
  obtain ⟨c,h⟩ := hp
  obtain ⟨d,k⟩ := hq
  refine ⟨c+d, ?_⟩
  filter_upwards [h,k] with ε he ke
  rw [ENNReal.coe_add,add_mul]
  exact add_le_add he ke

private lemma small_of_linear (q : ℝ → ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ᶠ ε in 𝓝[>] 0, q ε ≤ ENNReal.ofReal (c*ε)) : Small q := by
  refine ⟨⟨c,hc⟩, ?_⟩
  have r : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [h, self_mem_nhdsWithin, r.eventually (eventually_ge_atTop 1)] with ε he e j
  erw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (le_of_lt e) j) hc))

lemma Small.tendsto {q} (h : Small q) : Tendsto q (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,h⟩ := h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall
    (fun _ => zero_le)) h
  simp_rw [Real.log_inv, mul_neg]
  have ht := Real.continuous_mul_log.neg.tendsto 0
  have hp := ENNReal.Tendsto.const_mul (a := C)
    ((ENNReal.continuous_ofReal.tendsto _).comp ht) (Or.inr ENNReal.coe_ne_top)
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa using hp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (H : Harmonic K)

/-- Trace norm of the difference of graded operators (sum of
absolute scalar error on degree 0 and 2 and trace norm on degree 1). -/
def error (b c : C_c(TimeGroup K, ℂ)) :=
  ‖graphMu b - graphMu c‖ₑ + ‖graphNu b - graphNu c‖ₑ +
    eTraceNorm (graphOp H b - graphOp H c)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem error_trace (b c : C_c(TimeGroup K, ℂ)) :
    error H b c = ∑ d, eTraceNorm (H.graphAverage b d - H.graphAverage c d) := by
  have scalar (p q : ℂ →L[ℂ] ℂ) (a b : ℂ)
      (hp : ∀ x, p x = a*x) (hq : ∀ x, q x = b*x) :
      eTraceNorm (p-q) = ‖a-b‖ₑ := by
    have e : p - q = (a-b) • ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp [hp, hq]
    rw [e,eTraceNorm_smul,eTraceNorm_id]
    simp
  have z := scalar _ _ _ _ (H.graphAverage_zero b) (H.graphAverage_zero c)
  have t := scalar _ _ _ _ (H.graphAverage_two b) (H.graphAverage_two c)
  rw [Fin.sum_univ_three,H.graphAverage_one,H.graphAverage_one]
  unfold error
  rw [← z,← t]
  exact add_right_comm ..

/-- Middle spectral input, each radial cutoff. -/
def Sharp : Prop :=
  ∀ (q : LieQuotient K) (f : TimeGroup q.G → ℂ), IsGroupTest f → f 1 = 0 →
  ∀ {a : Shape} (θ : ℝ → TimeGroup q.G → ℝ), IsCut a θ →
    Small fun ε => Price.rt H (lift q (bit θ f ε))


open _root_.NumberField in
/-- kern:cutoff. We also record rate in a comparison gauge. -/
def Cutoff : Prop :=
  ∀ b : C_c(TimeGroup K, ℂ), CylTest b → b 1 = 0 →
    ∃ c : ℝ → C_c(TimeGroup K, ℂ),
      (∀ ε, CylTest (c ε) ∧ 1 ∉ tsupport (c ε) ∧
        Function.support (c ε) ⊆ Function.support b) ∧
      (Small fun ε => error H b (c ε)) ∧
      (∀ W, Price H W → Small fun ε => W (⇑b - ⇑(c ε))) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, ∀ x : PlacePt K,
         dist (bar x (c ε)) (bar x b) < δ) ∧
      ∃ s : Set (Place ℚ), s.Finite ∧ ∀ x : PlacePt K, x.rational ∉ s →
        bar x b = 0 ∧ ∀ ε, bar x (c ε) = 0

variable {H}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma small_error (T : ℝ) (b : C_c(TimeGroup K, ℂ)) (c : ℝ → C_c(TimeGroup K, ℂ))
    (bx : ∀ ε, Box T (⇑b - ⇑(c ε)))
    (sup : Small fun ε => ⨆ z, ‖(⇑b - ⇑(c ε)) z‖ₑ)
    (rt : Small fun ε => Price.rt H (⇑b - ⇑(c ε))) :
    Small fun ε => error H b (c ε) := by
  have mass {g : TimeGroup K → ℂ} (cont : Continuous g) :
      Small fun ε => ‖∫ z, g z * (b - c ε) z ∂kappa K‖ₑ := by
    obtain ⟨C,hC⟩ := Criterion.mass_of_eval
      (W := fun f => ⨆ z, ‖f z‖ₑ) (fun f _ z => le_iSup (fun z => ‖f z‖ₑ) z)
      cont (kappa K) T
    exact sup.of_le C fun ε => (enorm_integral_le_lintegral_enorm _).trans
      (hC _ (test_cc (b - c ε)) (bx ε))
  simp only [error, ← map_sub, ← Price.rt_cc]
  refine ((Small.add ?_ ?_).add rt)
  · simpa only [graphMu_apply, one_mul] using mass (g := fun _ => 1) continuous_const
  · have e (d : C_c(TimeGroup K, ℂ)) : graphNu d = ∫ z, (scale z : ℂ) * d z ∂kappa K := by
      rw [graphNu_apply]
      congr 1
      funext z
      exact mul_comm ..
    simp_rw [e]
    exact mass (g := fun z => scale z) (by fun_prop)

variable [Wave K] [WaveContact K] [Wave.Tails K] [LocalReg K] [PrimeDistribution K]

theorem cutoff (s : Sharp H) : Cutoff H := by
  intro b tb bz
  obtain ⟨q,f,tf,hf⟩ := tb.eventually.exists
  change ⇑b = lift q f at hf
  have fz : f 1 = 0 := by simpa [hf,lift] using bz
  obtain ⟨T,w⟩ := (show Test f from ⟨tf.smooth.continuous,tf.hasCompactSupport⟩).box
  obtain ⟨a⟩ := shape_exists
  obtain ⟨θ,h⟩ := cut_exists (G := TimeGroup q.G) a
  have tc ε := test q (away_test h tf ε)
  let c (ε : ℝ) : C_c(TimeGroup K, ℂ) :=
    ⟨⟨_,(tc ε).continuous⟩,(tc ε).hasCompactSupport⟩
  have sub ε : ⇑b - ⇑(c ε) = lift q (bit θ f ε) := by
    rw [hf]; exact sub_sub_cancel _ _
  have bw ε : Box T (⇑b - ⇑(c ε)) := by rw [sub]; exact box q (bit_box θ w ε)
  have rt : Small fun ε => Price.rt H (⇑b - ⇑(c ε)) := by
    simp_rw [sub]
    exact s q f tf fz θ h
  refine ⟨c,fun ε => ⟨tc ε, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto (TimeGroup.map q.proj) (𝓝 1) (𝓝 1) :=
      by simpa using (TimeGroup.map q.proj).continuous.tendsto 1
    exact notMem_tsupport_iff_eventuallyEq.mpr ((away_germ h ε).comp_tendsto ht)
  · intro z hz e
    apply hz
    rw [hf] at e
    change f (TimeGroup.map q.proj z) = 0 at e
    change away θ f ε (TimeGroup.map q.proj z) = 0
    simp [away,bit,e]
  · refine small_error T b c bw ?_ rt
    obtain ⟨C,hC,hb⟩ := (h.zooming tf.smooth fz).bound
    apply small_of_linear _ C hC
    filter_upwards [hb] with ε hε
    rw [sub]
    apply iSup_le
    intro z
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hε (TimeGroup.map q.proj z))
  · intro W p
    obtain ⟨C,hC⟩ := p.compare.2 T
    exact rt.of_le C fun ε => hC _ ((test_cc b).sub (test_cc _)) (bw ε)
  · rw [hf]
    exact fun _ => local_limit q h tf fz
  · rw [hf]
    obtain ⟨u,hu,hu'⟩ := finite q T
    exact ⟨u,hu,fun x hx => ⟨hu' f w x hx, fun ε => hu' _ (away_box θ w ε) x hx⟩⟩

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
