module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.Sparse
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Torus equidistribution and univariate specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
open MeasureTheory LPoly Filter
open scoped Topology

attribute [local instance] torusProb
local notation "𝕋" => UnitAddCircle

variable {n : ℕ}

/-- Kronecker substitution on exponents. -/
def weight (N : ℕ) (a : Fin n → ℤ) : ℤ := ∑ i, a i * N^i.val

def line (N : ℕ) (x : 𝕋) (i : Fin n) : 𝕋 := ((N:ℤ)^i.val) • x

open Polynomial in
lemma eventually_weight_nonzero {a : Fin n → ℤ} (ha : a ≠ 0) :
    ∀ᶠ N in atTop, weight N a ≠ 0 := by
  let p := ∑ i, monomial i.val (a i)
  have hp : p ≠ 0 := by
    intro h
    apply ha
    funext i
    have : p.coeff i.val = a i := by
      simp [p, Fin.val_inj, coeff_monomial]
    simpa [h] using this.symm
  obtain ⟨x,hx⟩ := (finite_setOfPred_isRoot hp).bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with N h
  intro he
  have : p.IsRoot N := by simpa [IsRoot.def, p, eval_finsetSum, eval_monomial, weight] using he
  exact h.not_ge (hx this)

lemma eventually_weight_inj (s : Finset (Fin n → ℤ)) :
    ∀ᶠ N in atTop, Set.InjOn (weight (n := n) N) ↑s := by
  suffices h : ∀ᶠ N in atTop, ∀ a ∈ s, ∀ b ∈ s, weight N a = weight N b → a = b by
    exact h.mono (fun N h _ ha _ hb => h _ ha _ hb)
  simp only [eventually_all_finset]
  intro a _ b _
  by_cases he : a = b
  · exact Eventually.of_forall fun _ _ => he
  filter_upwards [eventually_weight_nonzero (sub_ne_zero.mpr he)] with N h
  simpa [weight, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using
    (show weight N (a-b) = 0 → a = b from fun h' => (h h').elim)

def freq (a : Fin n → ℤ) (t : Fin n → 𝕋) : 𝕋 := ∑ i, a i • t i

lemma freq_line (a : Fin n → ℤ) (N : ℕ) (x : 𝕋) :
    freq a (line N x) = weight N a • x := by
  simp [freq, line, weight, Finset.sum_smul, mul_smul]

lemma mp_freq {a : Fin n → ℤ} (ha : a ≠ 0) : MeasurePreserving (freq a) := by
  refine mp_surj (by unfold freq; fun_prop)
    (fun _ _ => by simp [freq, smul_add, Finset.sum_add_distrib]) ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  intro x
  refine ⟨Pi.single i (DivisibleBy.div x (a i)), ?_⟩
  rw [freq, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same, DivisibleBy.div_cancel x hi]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]

private def toUnitHom : 𝕋 →+ Additive (ℂˣ) where
  toFun x := .ofMul (toUnit x)
  map_zero' := toUnit_zero
  map_add' := toUnit_add

lemma mon_freq (a : Fin n → ℤ) (t : Fin n → 𝕋) :
    mon (toUnit ∘ t) a = toUnit (freq a t) := by
  change (∏ i, (toUnitHom (t i)).toMul ^ a i) = (toUnitHom _).toMul
  rw [freq, map_sum]
  simp

lemma int_mp {X Y V : Type*} [MeasureSpace X] [MeasureSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → Y} (hf : MeasurePreserving f) {g : Y → V} (hg : StronglyMeasurable g) :
    (∫ x, g (f x)) = ∫ y, g y := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable, hf.map_eq]

lemma int_cont {X V : Type*} [TopologicalSpace X] [CompactSpace X] [MeasureSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup V] {f : X → V} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_line (N : ℕ) : Continuous (line (n := n) N) := by unfold line; fun_prop

open UnitAddTorus

private lemma mf (a : Fin n → ℤ) (t : Fin n → 𝕋) :
    mFourier a t = toUnit (freq a t) := by
  change (∏ i, ↑(toUnitHom (a i • t i)).toMul : ℂ) = ↑(toUnitHom _).toMul
  rw [freq, map_sum]
  simp

private lemma int_mf (a : Fin n → ℤ) :
    ∀ᶠ N in atTop, (∫ x, mFourier a (line N x)) = (∫ t : Fin n → 𝕋, mFourier a t) := by
  by_cases ha : a = 0
  · subst a; simp [mFourier_zero]
  filter_upwards [eventually_weight_nonzero ha] with N hn
  simp only [mf, freq_line]
  have mp : MeasurePreserving (fun x : 𝕋 => weight N a • x) :=
    mp_surj (by fun_prop) (smul_add _) (fun t => ⟨_, DivisibleBy.div_cancel t hn⟩)
  have hg : StronglyMeasurable (fun t => (toUnit t : ℂ)) :=
    (Units.continuous_val.comp continuous_toUnit).stronglyMeasurable
  exact (int_mp mp hg).trans (int_mp (mp_freq ha) hg).symm

private lemma int_span (f : C(Fin n → 𝕋, ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∀ᶠ N in atTop, (∫ x, f (line N x)) = ∫ t, f t := by
  induction hf using Submodule.span_induction with
  | mem _ h => rcases h with ⟨a,rfl⟩; exact int_mf a
  | zero => simp
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with N hf hg
    simp only [ContinuousMap.add_apply]
    rw [integral_add (int_cont f.continuous) (int_cont g.continuous), ← hf, ← hg]
    exact integral_add (int_cont (f.continuous.comp (continuous_line N)))
      (int_cont (g.continuous.comp (continuous_line N)))
  | smul c f _ hf =>
    filter_upwards [hf] with N hf
    simp only [ContinuousMap.smul_apply, integral_smul, hf]

private lemma dist_bound (f g : C(Fin n → 𝕋, ℂ))
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasureSpace X]
    [OpensMeasurableSpace X] [IsProbabilityMeasure (volume : Measure X)]
    {h : X → Fin n → 𝕋} (hh : Continuous h) :
    dist (∫ x, f (h x)) (∫ x, g (h x)) ≤ dist f g := by
  have hf : Integrable (fun x => f (h x)) := int_cont (f.continuous.comp hh)
  have hg : Integrable (fun x => g (h x)) := int_cont (g.continuous.comp hh)
  rw [dist_eq_norm, ← integral_sub hf hg]
  have hp : ∀ᵐ x ∂volume, ‖f (h x) - g (h x)‖ ≤ dist f g :=
    Eventually.of_forall fun x => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (h x)
  simpa using norm_integral_le_of_norm_le_const hp

private lemma equi_c (f : C(Fin n → 𝕋, ℂ)) :
    Tendsto (fun N => ∫ x, f (line N x)) atTop (𝓝 (∫ t, f t)) := by
  have hm : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) : Set C(Fin n → 𝕋, ℂ)) at hm
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hm _ (half_pos hε)
  filter_upwards [int_span g hg] with N hn
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, g (line N x)) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ ?_) (add_halves ε)
  · exact (dist_bound f g (continuous_line N)).trans_lt hd
  · rw [hn, dist_comm]
    exact (dist_bound f g continuous_id).trans_lt hd

lemma equi {f : (Fin n → 𝕋) → ℝ} (hf : Continuous f) :
    Tendsto (fun N => ∫ x, f (line N x)) atTop (𝓝 (∫ t, f t)) := by
  rw [Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff]
  simp only [Function.comp_def, ← integral_complex_ofReal]
  exact equi_c ⟨_, Complex.continuous_ofReal.comp hf⟩

/-- Univariate Kronecker specialization. -/
def spec (p : LPoly qbar n) (N : ℕ) : LPoly qbar 1 :=
  expand p fun a _ => weight N a

lemma Ordinary.spec {p : LPoly qbar n} (hp : Ordinary p) (N : ℕ) : Ordinary (spec p N) :=
  hp.expand fun _ ha _ => Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by positivity)

lemma spec_ne {p : LPoly qbar n} (hp : p ≠ 0) :
    ∀ᶠ N in atTop, spec p N ≠ 0 := by
  obtain ⟨a,ha⟩ := support_nonempty hp
  filter_upwards [eventually_weight_inj p.coeff.support] with N hn
  refine ne_of_mem (a := fun _ => weight N a) ?_
  rw [Finsupp.mem_support_iff, spec, coeff_expand _ _ ha]
  · exact Finsupp.mem_support_iff.mp ha
  · exact fun _ hx _ hy he => hn hx hy (congrFun he 0)

def func (p : LPoly qbar n) (t : Fin n → 𝕋) : ℂ := eval (toUnit ∘ t) p

lemma continuous_func (p : LPoly qbar n) : Continuous (func p) := continuous_torus_eval p

lemma func_line (p : LPoly qbar n) (N : ℕ) (x : 𝕋) :
    func p (line N x) = ∑ a ∈ p.coeff.support, p.coeff a * ch (weight N a) x := by
  rw [func, eval_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mon_freq, freq_line]
  rfl

lemma func_spec (p : LPoly qbar n) (N : ℕ) (t : Fin 1 → 𝕋) :
    func (spec p N) t = func p (line N (t 0)) := by
  rw [func_line, func, spec, expand, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_single, mon_freq, freq, Fin.sum_univ_one]
  rfl

lemma eval_mp (i : Fin n) : MeasurePreserving (fun t : Fin n → 𝕋 => t i) :=
  mp_surj (continuous_apply i) (fun _ _ => rfl) fun x => ⟨fun _ => x,rfl⟩

lemma spec_bound {p : LPoly qbar n} (hp : Ordinary p) (hp' : p ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ N in atTop, ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      volume.real {x | ‖func (spec p N) x‖ < t^D} ≤ 2*t := by
  obtain ⟨a,ha⟩ := support_nonempty hp'
  obtain ⟨k,hk⟩ := hp.2 a
  have hk0 : k ≠ 0 := fun h => Finsupp.mem_support_iff.mp ha (by rw [hk, h, Int.cast_zero])
  have hc : 1 ≤ ‖(p.coeff a : ℂ)‖ := by
    rw [hk]; simp
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk0; omega)
  let D := power (p.coeff.support.card-1)
  refine ⟨D, power_pos _, ?_⟩
  filter_upwards [eventually_weight_inj p.coeff.support] with N hn
  intro t ht ht'
  simp only [func_spec]
  have hm : MeasurableSet {x | ‖func p (line N x)‖ < t^D} :=
    (isOpen_lt ((continuous_func p).comp (continuous_line _)).norm continuous_const).measurableSet
  refine le_trans (le_of_eq ((eval_mp (0 : Fin 1)).measureReal_preimage hm.nullMeasurableSet)) ?_
  refine le_trans (measureReal_mono ?_) (sparse _ _ hn (fun a => p.coeff a) ha t ht ht')
  intro x hx
  rw [Set.mem_ofPred, func_line] at hx
  exact hx.trans_le (le_mul_of_one_le_left (by positivity) hc)

open Real

def small (j : ℕ) : ℝ := (1/2)^j

lemma small_pos (j : ℕ) : 0 < small j := by unfold small; positivity

lemma small_succ (j : ℕ) : small (j+1) = small j / 2 := by
  unfold small; rw [pow_succ]; ring

lemma small_le (j : ℕ) : small j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma small_lim : Tendsto small atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def trunc (D j : ℕ) (z : ℂ) := log (max (small j ^ D) ‖z‖)

lemma continuous_trunc (D j : ℕ) : Continuous (trunc D j) :=
  (continuous_const.max continuous_norm).log (fun _ => (lt_max_of_lt_left
    (pow_pos (small_pos _) _)).ne')

def avg (p : LPoly qbar n) (D j : ℕ) := ∫ x, trunc D j (func p x)

lemma avg_lim {p : LPoly qbar n} (hp : p.MalogRegular) {D : ℕ} (hd : 0 < D) :
    Tendsto (avg p D) atTop (𝓝 (malog p)) := by
  change Tendsto _ _ (𝓝 (∫ x, log ‖func p x‖))
  refine tendsto_integral_of_dominated_convergence (fun x => ‖log ‖func p x‖‖)
    (fun j => ((continuous_trunc D j).comp (continuous_func p)).aestronglyMeasurable)
    hp.2.norm ?_ ?_
  · intro j
    filter_upwards [hp.1] with x hx
    unfold trunc
    rcases le_total (small j ^ D) ‖func p x‖ with h|h
    · rw [max_eq_right h]
    · have hn := log_nonpos (pow_pos (small_pos j) D).le
        (pow_le_one₀ (small_pos j).le (small_le j))
      have hl := log_le_log (show 0 < ‖func p x‖ from norm_pos_iff.mpr hx) h
      rw [max_eq_left h, norm_of_nonpos hn, norm_of_nonpos (hl.trans hn)]
      exact neg_le_neg hl
  · filter_upwards [hp.1] with x hx
    have hs := small_lim.pow D
    rw [zero_pow hd.ne'] at hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (ge_mem_nhds
      (show 0 < ‖func p x‖ from norm_pos_iff.mpr hx))] with j hj
    exact (congrArg log (max_eq_right hj)).symm

lemma avg_spec (p : LPoly qbar n) (D j : ℕ) :
    Tendsto (fun N => avg (spec p N) D j) atTop (𝓝 (avg p D j)) := by
  have hc := (continuous_trunc D j).comp (continuous_func p)
  refine (equi hc).congr fun N => ?_
  simp only [avg, func_spec]
  exact (int_mp (eval_mp (0 : Fin 1)) (hc.comp (continuous_line N)).stronglyMeasurable).symm

def err (D j : ℕ) : ℝ := 4 * log (2^D) * small j

lemma avg_error {p : LPoly qbar n} (hp : p.MalogRegular) {D : ℕ} (hd : 0 < D)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      volume.real {x | ‖func p x‖ < t^D} ≤ 2*t)
    (j : ℕ) (hj : 0 < j) : dist (avg p D j) (malog p) ≤ err D j := by
  let K := log (2^D)
  have hK : 0 ≤ K := log_nonneg (one_le_pow₀ (by norm_num))
  let f k := fun x => trunc D k (func p x)
  have hf (k) : Integrable (f k) := int_cont ((continuous_trunc D k).comp (continuous_func p))
  have hstep (k : ℕ) (hk : 0 < k) :
      dist (avg p D k) (avg p D (k+1)) ≤ err D k - err D (k+1) := by
    let S := {x | ‖func p x‖ < small k ^ D}
    have hS : MeasurableSet S :=
      (isOpen_lt (continuous_func p).norm continuous_const).measurableSet
    have hm : volume.real S ≤ 2 * small k := by
      apply hb _ (small_pos _)
      cases k with
      | zero => omega
      | succ l => rw [small_succ]; linarith [small_le l]
    rw [dist_eq_norm, avg, avg, ← integral_sub (hf k) (hf (k+1))]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_trans (integral_mono ((hf k).sub (hf (k+1))).norm
      ((integrable_const K).indicator hS) ?_) ?_
    · intro x
      change ‖trunc _ _ _ - trunc _ _ _‖ ≤ _
      unfold trunc
      have le : small (k+1)^D ≤ small k^D :=
        pow_le_pow_left₀ (small_pos _).le (by rw [small_succ]; linarith [small_pos k]) D
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        change ‖func p x‖ < small k ^ D at hx
        rw [max_eq_left hx.le]
        have h1 := log_le_log (pow_pos (small_pos (k+1)) D)
          (le_max_left _ ‖func p x‖)
        have h2 := log_le_log (lt_max_of_lt_left (pow_pos (small_pos (k+1)) D))
          (max_le le hx.le)
        rw [norm_of_nonneg (sub_nonneg.mpr h2)]
        apply le_trans (sub_le_sub_left h1 _)
        rw [small_succ, div_pow, log_div (pow_pos (small_pos _) _).ne' (by positivity)]
        exact (sub_sub_cancel _ K).le
      · rw [Set.indicator_of_notMem hx]
        have : small k ^ D ≤ ‖func p x‖ := not_lt.mp hx
        rw [max_eq_right this, max_eq_right (le.trans this), sub_self, norm_zero]
    · rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right hm hK) ?_
      rw [err, err, small_succ]
      apply le_of_eq
      unfold K
      ring
  apply le_of_tendsto (tendsto_const_nhds.dist (avg_lim hp hd))
  filter_upwards [eventually_ge_atTop j] with k hk
  suffices dist (avg p D j) (avg p D k) ≤ err D j - err D k from
    this.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hK) (small_pos k).le))
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    refine (dist_triangle _ (avg p D k) _).trans ?_
    linarith [hstep k (hj.trans_le hk)]

variable (reg : ∀ {n} (p : LPoly qbar n), p ≠ 0 → p.MalogRegular)
include reg

lemma specialization {p : LPoly qbar n} (hp : Ordinary p) (hp' : p ≠ 0) :
    Tendsto (fun N => malog (spec p N)) atTop (𝓝 (malog p)) := by
  obtain ⟨D,hd,hb⟩ := spec_bound hp hp'
  have herr : Tendsto (err D) atTop (𝓝 0) := by
    unfold err
    simpa only [mul_zero] using small_lim.const_mul (4 * log (2^D))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < ε/3 := by positivity
  obtain ⟨j, hj, he, ha⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((herr.eventually (gt_mem_nhds ht)).and
      (Metric.tendsto_nhds.mp (avg_lim (reg p hp') hd) _ ht))).exists
  filter_upwards [hb,spec_ne hp',Metric.tendsto_nhds.mp (avg_spec p D j) _ ht]
    with N hb hn ha'
  have h := (dist_comm _ _).trans_le (avg_error (reg _ hn) hd hb j hj)
  change err D j < _ at he
  exact (dist_triangle4 _ (avg (spec p N) D j) (avg p D j) _).trans_lt (by linarith)

lemma measures_subset_closure (d : ℕ) : measures d ⊆ closure (measures 1) := by
  rintro _ ⟨n,-,p,hp,hp',rfl⟩
  refine mem_closure_of_tendsto (specialization reg hp hp').rexp ?_
  filter_upwards [spec_ne hp'] with N hn
  exact ⟨1,le_rfl,_,hp.spec N,hn,rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
