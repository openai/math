module

public import OAI.NumberTheory.Transcendence.Geo.QC.Annulus
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Laurent expansion

Characterize holomorphic functions with parameters on a polyannulus by
their Laurent coefficients, with normal convergence locally. The growth
hypothesis uses only walls with all coordinates nonzero; allowing the
coordinate zero in the domain changes only the support condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Laurent
open UnitAddTorus Set

variable {ι : Type} [Fintype ι]

private lemma summable_tensor (f : ι → ℤ → ℝ) (hf : ∀ i n, 0 ≤ f i n)
    (hs : ∀ i, Summable (f i)) :
    Summable (fun m : ι → ℤ => ∏ i, f i (m i)) := by
  classical
  refine summable_of_sum_le (fun _ => Finset.prod_nonneg (fun _ _ => hf _ _))
    (c := ∏ i, ∑' n, f i n) (fun s => ?_)
  let t i := s.image (fun m => m i)
  calc
    _ ≤ ∑ m ∈ Fintype.piFinset t, ∏ i, f i (m i) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hm => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hm)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hf _ _))
    _ = ∏ i, ∑ n ∈ t i, f i n := (Finset.prod_univ_sum ..).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _)
      (fun i _ => (hs i).sum_le_tsum _ fun _ _ => hf _ _)


omit [Fintype ι] in
private lemma straddle (b : Box ι) (i : ι) {z} (hz : z ∈ b.ax i) :
    ∃ (q : ℝ) (y : Bool → ℂ), 0 < q ∧ q < 1 ∧ (∀ j, y j ∈ b.ax i ∧ y j ≠ 0) ∧
      ‖z‖ < ‖y true‖ * q ∧ (z ≠ 0 → ‖y false‖ < ‖z‖ * q) := by
  by_cases h : z = 0
  · subst z
    exact ⟨1/2, fun _ => b.refPt i, by norm_num, by norm_num,
      fun _ => ⟨b.ref_mem i, b.ref_ne i⟩,
      by rw [norm_zero]; exact mul_pos (norm_pos_iff.mpr (b.ref_ne i)) (by norm_num),
      fun e => (e rfl).elim⟩
  obtain ⟨r, hr, hr', hp, hm⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r⁻¹ • z ∈ b.ax i ∧ r • z ∈ b.ax i := by
    refine Eventually.exists (f := 𝓝[<] (1 : ℝ)) ?_
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) ?_
    refine Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    have : ContinuousAt (fun r : ℝ => (r⁻¹ • z, r • z)) 1 := by fun_prop (disch := norm_num)
    exact this (((b.isOpen_ax i).prod (b.isOpen_ax i)).mem_nhds (by simp [hz]))

  obtain ⟨q,rq,hq⟩ := exists_between hr'
  refine ⟨q, fun j => cond j (r⁻¹ • z) (r • z), hr.trans rq, hq,
    Bool.rec ⟨hm, smul_ne_zero hr.ne' h⟩ ⟨hp, smul_ne_zero (inv_ne_zero hr.ne') h⟩, ?_, fun _ => ?_⟩
  · change ‖z‖ < ‖r⁻¹ • z‖ * q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mul_assoc, lt_inv_mul_iff₀ hr, mul_comm]
    exact mul_lt_mul_of_pos_left rq (norm_pos_iff.mpr h)
  · change ‖r • z‖ < ‖z‖ * q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact mul_lt_mul_of_pos_left rq (norm_pos_iff.mpr h)

omit [Fintype ι] in
private lemma wall (b : Box ι) (i : ι) {z} (hz : z ∈ b.ax i) :
    ∃ (q : ℝ) (y : Bool → ℂ), 0 < q ∧ q < 1 ∧ (∀ j, y j ∈ b.ax i ∧ y j ≠ 0) ∧
      ∀ᶠ w in 𝓝 z, ∀ m : ℤ, (z = 0 → 0 ≤ m) →
        ‖w ^ m‖ ≤ ‖y (decide (0 ≤ m)) ^ m‖ * q ^ m.natAbs := by
  obtain ⟨q,y,hq,hq',hy,hp,hn⟩ := straddle b i hz
  refine ⟨q,y,hq,hq',hy,?_⟩
  have p := continuous_norm.continuousAt.eventually (gt_mem_nhds hp)
  have n : ∀ᶠ w in 𝓝 z, z ≠ 0 → ‖y false‖ < ‖w‖ * q := by
    by_cases h : z ≠ 0
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact (continuous_norm.mul continuous_const).continuousAt.eventually (lt_mem_nhds (hn h))
    · simp [h]
  filter_upwards [p,n] with w hw hw' m hm
  cases m with
  | ofNat m =>
    simpa [norm_pow, mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hw.le m
  | negSucc m =>
    have hl := hw' (fun e => by have := hm e; omega)
    have hy' := norm_pos_iff.mpr (hy false).2

    have hw₀ := pos_of_mul_pos_left (hy'.trans hl) hq.le
    have h : ‖w‖⁻¹ ≤ ‖y false‖⁻¹ * q := by
      rw [le_inv_mul_iff₀ hy', ← div_eq_mul_inv, div_le_iff₀ hw₀, mul_comm q]
      exact hl.le
    rw [decide_eq_false (by omega), zpow_negSucc, zpow_negSucc,
      norm_inv, norm_inv, norm_pow, norm_pow, ← inv_pow, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hw₀.le) h (m+1)).trans (mul_pow ..).le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Expansion (P : Opens E) (b : Box ι) (c : (ι → ℤ) → E → ℂ) : Prop where
  analytic (m) : AnalyticOnNhd ℂ (c m) P
  allowed {p} (hp : p ∈ P) (m) : c m p ≠ 0 → b.Allowed m
  growth {p} (hp : p ∈ P) {z} (hz : z ∈ b.domain) (hz' : ∀ i, z i ≠ 0) :
    ∃ C, ∀ᶠ q in 𝓝 p, ∀ m, ‖c m q * mono m z‖ ≤ C

def term (c : (ι → ℤ) → E → ℂ) (m) (x : E × (ι → ℂ)) :=
  c m x.1 * mono m x.2

def total (c : (ι → ℤ) → E → ℂ) (x : E × (ι → ℂ)) :=
  ∑' m, term c m x

variable {P : Opens E} {b : Box ι} {f : E × (ι → ℂ) → ℂ} {p : E}

lemma IsHol.expansion [FiniteDimensional ℂ E] (h : IsHol P b f) :
    Expansion P b (coeff b f) :=
  ⟨h.coeff_analytic, h.coeff_allowed, fun hp _ hz _ => h.growth hp hz⟩

namespace Expansion

variable {c : (ι → ℤ) → E → ℂ} (hc : Expansion P b c)
include hc

lemma normal (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    ∃ M : (ι → ℤ) → ℝ, Summable M ∧
      ∀ᶠ x in 𝓝 (p,z), ∀ m, ‖term c m x‖ ≤ M m := by
  choose q y hq hq' hy h using fun i => wall b i (hz i)
  let Y (j : ι → Bool) (i) := y i (j i)
  choose C hC using fun j => hc.growth hp (z := Y j)
    (fun i => (hy i _).1) (fun i => (hy i _).2)
  obtain ⟨K,hK⟩ := (finite_range C).bddAbove
  refine ⟨fun m => max K 0 * ∏ i, q i ^ (m i).natAbs, Summable.mul_left _
    (summable_tensor (fun i n => q i ^ n.natAbs) (fun i _ => pow_nonneg (hq i).le _) ?_), ?_⟩
  · intro i
    simpa [summable_int_iff_summable_nat_and_neg] using
      summable_geometric_of_lt_one (hq i).le (hq' i)
  have he := eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt (x := (p,z)) |>.eventually (h i)
  filter_upwards [continuous_fst.continuousAt.eventually (P.isOpen.mem_nhds hp),
    continuous_fst.continuousAt.eventually (eventually_all.mpr hC), he]
    with x hxp hxc hx m
  have hn : 0 ≤ ∏ i, q i ^ (m i).natAbs := Finset.prod_nonneg fun i _ => pow_nonneg (hq i).le _

  by_cases hm : c m x.1 = 0
  · rw [term, hm, zero_mul, norm_zero]; exact mul_nonneg (le_max_right ..) hn
  let j (i) := decide (0 ≤ m i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hxc j m).trans ((hK (mem_range_self j)).trans (le_max_left _ 0))) hn)
  rw [term, norm_mul, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mono, mono, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hx i _ fun e =>
    hc.allowed hxp m hm i (e ▸ hz i)


lemma hasSum (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    HasSum (fun m => term c m (p,z)) (total c (p,z)) := by
  obtain ⟨M,hs,he⟩ := hc.normal hp hz
  exact (hs.of_norm_bounded he.self_of_nhds).hasSum

lemma tendsto :
    TendstoLocallyUniformlyOn (fun s x => ∑ m ∈ s, term c m x)
      (total c) atTop ((P : Set E) ×ˢ b.domain) := by
  intro u hu x hx
  obtain ⟨M,hs,he⟩ := hc.normal hx.1 hx.2
  exact ⟨_, mem_nhdsWithin_of_mem_nhds he,
    tendstoUniformlyOn_tsum hs (s := {x | ∀ m, ‖term c m x‖ ≤ M m}) (fun m _ h => h m) u hu⟩

lemma analytic_term (m) :
    AnalyticOnNhd ℂ (term c m) ((P : Set E) ×ˢ b.domain) := by
  intro x hx
  by_cases h : b.Allowed m
  · exact ((hc.analytic m _ hx.1).comp analyticAt_fst).mul
      ((b.analytic_mono h _ hx.2).comp analyticAt_snd)
  · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (P.isOpen.mem_nhds hx.1)] with y hy
    rw [term, not_ne_iff.mp (mt (hc.allowed hy m) h), zero_mul]


variable [FiniteDimensional ℂ E]

lemma isHol : IsHol P b (total c) :=
  ⟨Analytic.analyticOnNhd_of_limit hc.tendsto
    (.of_forall fun _ => .fun_sum (fun _ _ => (hc.analytic_term _).differentiableOn))
    (P.isOpen.prod b.isOpen)⟩

lemma sum_orbit (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    HasSum (fun m => term c m (p,z) • mFourier m) (orbitMap (total c) (p,z)) := by
  have h : Summable (fun m => term c m (p,z) • mFourier m) := by
    apply Summable.of_norm
    simpa only [norm_smul, mFourier_norm, mul_one] using (hc.hasSum hp hz).summable.norm
  convert h.hasSum using 1
  ext t
  have ht := (ContinuousMap.evalCLM ℂ t).hasSum h.hasSum
  rw [hc.isHol.orbit_apply hp hz]
  exact (hc.hasSum hp (b.mul_rot hz t)).unique (by
    simpa [wave, term, mono_mul, mul_assoc] using ht)

lemma coeff_total (hp : p ∈ P) (m) :
    coeff b (total c) m p = c m p := by
  have ht := (coeffMap m).hasSum (hc.sum_orbit hp b.ref_mem)
  have he : coeffMap m (orbitMap (total c) (p,b.refPt)) = term c m (p,b.refPt) := by
    rw [← ht.tsum_eq, tsum_eq_single m]
    · simp [coeff_wave]
    · intro n h
      simp [coeff_wave, Ne.symm h]
  rw [coeff, he, term]
  exact mul_div_cancel_right₀ _ (mono_ne m b.ref_ne)

end Expansion

variable [FiniteDimensional ℂ E]

namespace IsHol

variable (h : IsHol P b f)
include h

lemma hasSum (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    HasSum (fun m => term (coeff b f) m (p,z)) (f (p,z)) := by
  have hc : mFourierCoeff (orbitMap f (p,z)) = fun m => term (coeff b f) m (p,z) :=
    funext fun m => (h.projection m hp).2 z hz
  have hs : Summable (mFourierCoeff (orbitMap f (p,z))) := by
    rw [hc]; exact (h.expansion.hasSum hp hz).summable
  simpa only [hc, wave, rot_zero, mono_one, smul_eq_mul, mul_one,
    h.orbit_apply (x := (p,z)) hp hz] using
    hasSum_mFourier_series_apply_of_summable hs 0

lemma total_coeff (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    total (coeff b f) (p,z) = f (p,z) :=
  (h.hasSum hp hz).tsum_eq

lemma tendsto :
    TendstoLocallyUniformlyOn (fun s x => ∑ m ∈ s, term (coeff b f) m x)
      f atTop ((P : Set E) ×ˢ b.domain) :=
  h.expansion.tendsto.congr_right (fun _ hx => h.total_coeff hx.1 hx.2)

end IsHol


lemma Box.approx (w : Set (ι → ℂ)) (hw : ∀ z ∈ w, ∀ i, z i = 0 → 0 ∈ b.ax i)
    {g : (ι → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g b.domain)
    {K : Set (ι → ℂ)} (hK : IsCompact K) (hK' : K ⊆ b.domain)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ f w ∧ ∀ z ∈ K, ‖g z - f z‖ ≤ ε := by
  have h : IsHol (⊤ : Opens ℂ) b (g ∘ Prod.snd) :=
    ⟨fun _ hx => (hg _ hx.2).comp analyticAt_snd⟩
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    ((isCompact_singleton (x := (0 : ℂ))).prod hK)).mp
    (h.tendsto.mono (fun _ hx => ⟨trivial,hK' hx.2⟩))
  let c := coeff b (g ∘ (Prod.snd : ℂ × _ → _))
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε he).exists
  refine ⟨fun z => ∑ m ∈ s, c m 0 * mono m z, fun z hz => ?_, fun z hz =>
    (by rw [← dist_eq_norm]; exact (hs (0,z) ⟨rfl,hz⟩).le)⟩

  refine Finset.analyticAt_fun_sum _ (fun m _ => ?_)
  by_cases h0 : c m 0 = 0
  · simp only [h0, zero_mul]
    exact analyticAt_const
  · exact analyticAt_const.mul (mono_analytic m z
      (fun i e => h.coeff_allowed trivial m h0 i (hw z hz i e)))

end QC.Laurent
end OAI.NumberTheory.Transcendence
