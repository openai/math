module

public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon

import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Prod

/-! The sharp-window law (P6 ze:haar). -/

noncomputable section
public section

open Filter Topology MeasureTheory Set

namespace OAI.NumberTheory.Langlands.PrimeHorizon

open MeasureTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [PrimeHorizon K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (z : FinPlace F → ZF K ι) (hz : ∀ v, z v ∈ frobs K ι v)
    (f : KF K ι → ℂ) (hf : Continuous f) (hclass : ∀ x y, f (x * y * x⁻¹) = f y)

private def sample (h : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑' v : FinPlace F, (Real.log v.q / v.q * h (Real.log v.q - t)) • f (z v).2

include hz hf hclass in
private lemma smooth {h : ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    Tendsto (sample z f h) atTop (𝓝 ((∫ x, h x) • ∫ y, f y ∂haarProb (KF K ι))) := by
  let g : Multiplicative ℝ → ℝ := fun x => h x.toAdd
  let H : ZF K ι → ℂ := fun x => g x.1 • f x.2
  have hcH : Continuous H := ((show Continuous g from hh).comp continuous_fst).smul
    (hf.comp continuous_snd)
  have hH : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport g) from hc).prod isCompact_univ)
    intro x hx
    refine ⟨subset_tsupport g ?_, trivial⟩
    exact fun h0 => hx (by simp [H, h0])
  have hl := PrimeHorizon.tendsto ι univ_mem z (fun v _ => hz v) H hcH hH
    (fun x y => by simp [H, hclass])
  unfold TimeGroup.kappa at hl
  rw [integral_prod_smul g f] at hl
  refine hl.congr' (Eventually.of_forall fun t => ?_)
  simp only [H, g, sample, Prod.fst_mul, Prod.snd_mul, one_mul, toAdd_mul, toAdd_ofAdd,
    (hz _).1, mul_smul, neg_add_eq_sub]
  exact (Equiv.Set.univ _).tsum_eq (fun v : FinPlace F =>
    (Real.log v.q / v.q) • h (Real.log v.q - t) • f (z v).2)


omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [PrimeHorizon K] in
private lemma summable {h : ℝ → ℝ} (hc : HasCompactSupport h) (t : ℝ) :
    Summable (fun v : FinPlace F => (Real.log v.q / v.q * h (Real.log v.q - t)) • f (z v).2) := by
  have ht : Tendsto (fun v : FinPlace F => Real.log v.q) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)
  obtain ⟨b,hb⟩ := hc.isCompact.bddAbove
  apply summable_of_hasFiniteSupport
  apply (mem_cofinite.mp (ht.eventually (eventually_gt_atTop (b+t)))).subset
  intro v hv (he : b+t < Real.log v.q)
  have hn : h (Real.log v.q - t) ≠ 0 := fun h0 => hv (by simp [h0])
  exact (hb (subset_tsupport h hn)).not_gt (lt_sub_iff_add_lt.mpr he)


omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [PrimeHorizon K] in
private lemma error {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) {g h k : ℝ → ℝ}
    (hg : HasCompactSupport g) (hh : HasCompactSupport h) (hk : HasCompactSupport k)
    (h1 : g ≤ h) (h2 : h ≤ k) (t : ℝ) :
    dist (sample z f h t) (sample z f g t) ≤ (sample z (fun _ => C) (k - g) t).re := by
  unfold sample
  refine le_of_tendsto_of_tendsto' ((summable z f hh t).hasSum.dist (summable z f hg t).hasSum)
    (Complex.continuous_re.continuousAt.tendsto.comp (summable z (fun _ => C)
      (hk.sub hg) t).hasSum) fun s => ?_
  simp only [Function.comp_apply, dist_eq_norm, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  have hw : 0 ≤ Real.log v.q / v.q := div_nonneg
    (Real.log_pos (by exact_mod_cast v.one_lt_q)).le (by positivity)
  have nn := mul_nonneg hw (sub_nonneg.mpr (h1 (Real.log v.q - t)))
  rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_of_nonneg nn,
    Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (h2 _) _) hw)
    (hC _) (norm_nonneg _)
    (mul_nonneg hw (sub_nonneg.mpr ((h1 _).trans (h2 _))))


private def box (a b : ℝ) : ℝ → ℝ := (Ioo a b).indicator 1

private lemma ibox (a b) : Integrable (box a b) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)

private lemma value {a b : ℝ} (hab : a ≤ b) : ∫ x, box a b x = b - a := by
  rw [show box a b = (Ioo a b).indicator (fun _ => 1) from rfl,
    integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

private lemma bump {a b c d : ℝ} (ha : a < b) (hd : c < d) :
    ∃ g, Continuous g ∧ HasCompactSupport g ∧ box b c ≤ g ∧ g ≤ box a d := by
  obtain ⟨g,h1,h0,hc,hb⟩ := exists_continuous_one_zero_of_isCompact isCompact_Icc
    isOpen_Ioo.isClosed_compl (disjoint_compl_right_iff_subset.mpr
      (Icc_subset_Ioo ha hd))
  refine ⟨g,g.continuous,hc,fun x => ?_, fun x => ?_⟩
  · by_cases h : x ∈ Ioo b c
    · simpa [box, indicator_of_mem h] using (h1 (Ioo_subset_Icc_self h)).ge
    · simpa [box, indicator_of_notMem h] using (hb x).1
  · by_cases h : x ∈ Ioo a d
    · simpa [box, indicator_of_mem h] using (hb x).2
    · simpa [box, indicator_of_notMem h] using (h0 h).le

include hz hf hclass

private lemma rough {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (sample z f (box 0 ℓ)) atTop (𝓝 (ℓ • ∫ y, f y ∂haarProb (KF K ι))) := by
  let I := ∫ y, f y ∂haarProb (KF K ι)
  obtain ⟨C,hC⟩ := isCompact_range hf.norm |>.bddAbove
  have hC' : ∀ x, ‖f x‖ ≤ C := fun x => hC ⟨x, rfl⟩
  have hCp := (norm_nonneg _).trans (hC' 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (show 0 < min (ℓ/2) (ε / (4 * C + 2 * ‖I‖ + 1)) by positivity)
  obtain ⟨hs,hss⟩ := lt_min_iff.mp hδ'
  rw [lt_div_iff₀ (by positivity)] at hss
  obtain ⟨g,hg,kg,bg,bg'⟩ := bump hδ (show ℓ - δ < ℓ by linarith)
  obtain ⟨k,hk,kk,bk,bk'⟩ := bump (neg_lt_zero.mpr hδ) (show ℓ < ℓ + δ by linarith)
  have kc : HasCompactSupport (box 0 ℓ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (support_indicator_subset.trans Ioo_subset_Icc_self)
  have hl := (Complex.continuous_re.continuousAt.tendsto.comp
    (smooth z hz (fun _ => C) continuous_const (fun _ _ => rfl) (hk.sub hg) (kk.sub kg))).add
      ((smooth z hz f hf hclass hg kg).dist (tendsto_const_nhds (x := ℓ • I)))
  refine (hl.eventually (gt_mem_nhds (a := ε) ?_)).mono fun t ht =>
    lt_of_le_of_lt ((dist_triangle _ _ _).trans
      (add_le_add (error z f hC' kg kc kk bg' bk t) le_rfl)) ht
  have ig := hg.integrable_of_hasCompactSupport (μ := volume) kg
  have ik := hk.integrable_of_hasCompactSupport (μ := volume) kk
  have a := integral_mono (ibox _ _) ig bg
  have b := integral_mono ig (ibox _ _) bg'
  have c := integral_mono ik (ibox _ _) bk'
  rw [value (by linarith)] at a b c
  rw [integral_const, probReal_univ, one_smul, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_re, integral_sub' ik ig]
  change _ + dist ((∫ x, g x) • I) _ < ε
  rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr (show _ from (sub_zero ℓ) ▸ b))]
  calc
    _ ≤ (4 * δ) * C + (2 * δ) * ‖I‖ := by gcongr <;> linarith
    _ < ε := by linarith


omit hf hclass

/-- Sharp windows for any compact quotient, in particular P6 ze:haar. -/
theorem sharpWindow {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (q : KF K ι →ₜ* G)
    (hq : Function.Surjective q) (g : G → ℂ) (hg : Continuous g)
    (hc : ∀ x y, g (x * y * x⁻¹) = g y) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun t : ℝ => (1 / ℓ) • ∑' v : FinPlace F,
      if t < Real.log v.q ∧ Real.log v.q < t + ℓ then
        (Real.log v.q / v.q) • g (q (z v).2) else 0)
      atTop (𝓝 (∫ x, g x ∂haarProb G)) := by
  have h := (rough z hz _ (hg.comp (show Continuous q from q.continuous))
    (fun x y => by simp [hc]) hℓ).const_smul ℓ⁻¹
  rw [inv_smul_smul₀ hℓ.ne'] at h
  rw [← (haarProb_preserving q hq).map_eq,
    integral_map (show Continuous q from q.continuous).measurable.aemeasurable hg.aestronglyMeasurable]
  refine h.congr' (Eventually.of_forall fun t => ?_)
  rw [one_div]
  congr 1
  exact tsum_congr fun v => by
    simp only [box, Set.indicator, mem_Ioo, sub_pos, sub_lt_iff_lt_add', Function.comp_apply,
      Pi.one_apply]
    split <;> simp

end OAI.NumberTheory.Langlands.PrimeHorizon
