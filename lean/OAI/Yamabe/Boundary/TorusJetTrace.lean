module

public import OAI.Yamabe.Boundary.TorusJetDefs
public import OAI.Yamabe.Sobolev.ModeDerivatives
import OAI.Yamabe.Sobolev.Eval
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OAI

/-!
# The Fourier trace estimate

The squared ratio between target-trace and bulk weights sums to ≤16 on each
normal line. We apply Cauchy–Schwarz there to evaluate the normal series.
Differentiate it `m-1` times termwise on each line.
-/

noncomputable section
open Set Filter Yamabe.Sobolev
open scoped Topology Real

namespace Yamabe.Boundary.TorusJet.JetVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m i : ℕ}
local notation "K" => Fin 3 → ℤ
local notation "P" => Fin 4 → ℤ

private def idx : K × ℤ ≃ P :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (3 + 1) => ℤ))

private lemma neg_Ux (n : ℤ) (k : K) : -prependNormal n k = prependNormal (-n) (-k) := by
  ext j
  cases j using Fin.cases <;> simp [prependNormal]

/-! ## Ratio sum by telescoping -/

private lemma telesc {L W x : ℝ} (hp : 0 < L) (hx : 0 ≤ x)
    (hl : L ≤ W) (hw : x + 1 ≤ W) :
    L / W ^ 2 ≤ 4 * L / (L + x) - 4 * L / (L + (x + 1)) := by
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  have pw : 0 < W := hp.trans_le hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ L * ((2 * W) * (2 * W)) := by gcongr <;> linarith
    _ = _ := by ring

variable {s : ℝ}

private def ratio (s : ℝ) (k : K) (n : ℤ) : ℝ :=
  frequencyWeight (s - 1 / 2) k / frequencyWeight s (prependNormal n k)

private lemma ratio_point (hs : 1 ≤ s) (k : K) (n : ℤ) :
    (ratio s k n) ^ 2 ≤
      4 * (1 + ‖k‖) / (1 + ‖k‖ + ‖n‖) - 4 * (1 + ‖k‖) / (1 + ‖k‖ + (‖n‖ + 1)) := by
  have hk : 1 + ‖k‖ ≤ 1 + ‖prependNormal n k‖ := by
    gcongr
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      simpa [prependNormal] using norm_le_pi_norm (prependNormal n k) j.succ
  have hn : ‖n‖ + 1 ≤ 1 + ‖prependNormal n k‖ := by
    rw [add_comm]
    gcongr
    simpa [prependNormal] using norm_le_pi_norm (prependNormal n k) 0
  refine le_trans ?_ (telesc (by positivity) (norm_nonneg _) hk hn)
  rw [ratio, div_pow, div_le_div_iff₀ (sq_pos_of_pos (frequencyWeight_pos ..)) (by positivity)]
  have key : frequencyWeight (s + s - 2) k ≤ frequencyWeight (s + s - 2) (prependNormal n k) :=
    Real.rpow_le_rpow (by positivity) hk (by linarith)
  simp only [← frequencyWeight_one, pow_two, ← frequencyWeight_add]
  rw [show s - 1 / 2 + (s - 1 / 2) = 1 + (s + s - 2) by ring, frequencyWeight_add, mul_assoc]
  have e : frequencyWeight (s + s) (prependNormal n k) = frequencyWeight (s + s - 2) (prependNormal n k) * frequencyWeight (1 + 1) (prependNormal n k) := by
    rw [← frequencyWeight_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right key (frequencyWeight_pos ..).le) (frequencyWeight_pos ..).le

private lemma sum_ratio (hs : 1 ≤ s) (k : K) (t : Finset ℤ) :
    ∑ n ∈ t, (ratio s k n) ^ 2 ≤ 16 := by
  let f n := (ratio s k n) ^ 2
  let g (a : ℕ) := 4 * (1 + ‖k‖) / (1 + ‖k‖ + (a : ℝ))
  have side (σ : ℕ → ℤ) (he : ∀ a, ‖σ a‖ = (a : ℝ)) :
      Summable (fun a => f (σ a)) ∧ ∑' a, f (σ a) ≤ 4 := by
    have hb (N : ℕ) : ∑ a ∈ Finset.range N, f (σ a) ≤ 4 := calc
      _ ≤ ∑ a ∈ Finset.range N, (g a - g (a + 1)) := Finset.sum_le_sum fun a _ => by
        simpa only [f, g, he, Nat.cast_add, Nat.cast_one] using ratio_point hs k (σ a)
      _ = g 0 - g N := Finset.sum_range_sub' ..
      _ ≤ g 0 := sub_le_self _ (by unfold g; positivity)
      _ = 4 := by
        simp only [g, Nat.cast_zero, add_zero]
        exact mul_div_cancel_right₀ _ (by positivity)
    have h := summable_of_sum_range_le (fun _ => sq_nonneg _) hb
    exact ⟨h, le_of_tendsto' h.hasSum.tendsto_sum_nat hb⟩
  obtain ⟨hp, hp'⟩ := side (fun a => a) (by simp)
  obtain ⟨hm, hm'⟩ := side (fun a => -a) (by simp)
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hp, hm⟩
  refine (hf.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans ?_
  refine (le_add_of_nonneg_right (show 0 ≤ f 0 from sq_nonneg _)).trans ?_
  rw [← tsum_nat_add_neg hf, hp.tsum_add hm]
  exact (add_le_add hp' hm').trans (by norm_num)

/-! ## Column estimate: trace of order zero -/

section Line
variable (u : Modes (Fin 4) E s)

private def wt (k : K) (n : ℤ) : ℝ :=
    frequencyWeight s (prependNormal n k) * ‖u.coef (prependNormal n k)‖

private def energy (k : K) : ℝ := ∑' n, (wt u k n) ^ 2

omit [FiniteDimensional ℝ E] in
private lemma hasSum_wt :
    HasSum (fun p : K × ℤ => (wt u p.1 p.2) ^ 2) (‖u‖ ^ 2) := by
  rw [Modes.norm_sq]
  have h := idx.hasSum_iff.mpr (Summable.hasSum u.mem)
  exact h

omit [FiniteDimensional ℝ E] in
private lemma hasSum_energy : HasSum (energy u) (‖u‖ ^ 2) :=
  (hasSum_wt u).prod_fiberwise fun k => ((hasSum_wt u).summable.prod_factor k).hasSum

omit [FiniteDimensional ℝ E] in
private lemma line_bound (hs : 1 ≤ s) (k : K) (t : Finset ℤ) :
    (frequencyWeight (s - 1 / 2) k * (∑ n ∈ t, ‖u.coef (prependNormal n k)‖)) ^ 2 ≤ 16 * energy u k := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (ratio s k) (wt u k)
  have e (n) : ratio s k n * wt u k n = frequencyWeight (s - 1 / 2) k * ‖u.coef (prependNormal n k)‖ := by
    rw [ratio, wt, ← mul_assoc, div_mul_cancel₀ _ (frequencyWeight_pos ..).ne']
  simp only [e, ← Finset.mul_sum] at h
  exact h.trans (mul_le_mul (sum_ratio hs k t)
    (((hasSum_wt u).summable.prod_factor k).sum_le_tsum _ (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))

omit [FiniteDimensional ℝ E] in
private lemma summable_norm_line (hs : 1 ≤ s) (k : K) :
    Summable (fun n => ‖u.coef (prependNormal n k)‖) := by
  refine summable_of_sum_le
    (c := Real.sqrt (16 * energy u k) / frequencyWeight (s - 1 / 2) k) (fun n => norm_nonneg _) ?_
  intro t
  rw [le_div_iff₀' (frequencyWeight_pos ..)]
  exact Real.le_sqrt_of_sq_le (line_bound u hs k t)

private lemma summable_line (hs : 1 ≤ s) (k : K) :
    Summable (fun n => u.coef (prependNormal n k)) :=
  (summable_norm_line u hs k).of_norm

omit [FiniteDimensional ℝ E] in
private lemma traceCoefficient_zero_eq_sum (k : K) :
    traceCoefficient u.coef 0 k = ∑' n, u.coef (prependNormal n k) := by
  simp [traceCoefficient, row]

private lemma trace_point (hs : 1 ≤ s) (k : K) :
    (frequencyWeight (s - 1 / 2) k * ‖traceCoefficient u.coef 0 k‖) ^ 2 ≤ 16 * energy u k := by
  rw [traceCoefficient_zero_eq_sum]
  refine le_of_tendsto'
    ((((summable_line u hs k).hasSum.norm.const_mul _).pow 2)) ?_
  intro t
  refine le_trans ?_ (line_bound u hs k t)
  exact pow_le_pow_left₀ (mul_nonneg (frequencyWeight_pos ..).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (frequencyWeight_pos ..).le) _

private lemma modeSq_trace (hs : 1 ≤ s) : WeightedSquareSummable (s - 1 / 2)
    (traceCoefficient u.coef 0) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (trace_point u hs)
    ((hasSum_energy u).summable.mul_left _)

private lemma norm_trace (hs : 1 ≤ s) :
    ‖(⟨_, modeSq_trace u hs⟩ : Modes (Fin 3) E (s - 1 / 2))‖ ≤ 4 * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Modes.norm_sq, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
  exact hasSum_le (trace_point u hs) (Summable.hasSum (modeSq_trace u hs))
    ((hasSum_energy u).mul_left _)

private def traceBase (hs : 1 ≤ s) :
    Modes (Fin 4) E s →L[ℝ] Modes (Fin 3) E (s - 1 / 2) :=
  LinearMap.mkContinuous
    { toFun u := ⟨_, modeSq_trace u hs⟩
      map_add' x y := by
        ext k
        change traceCoefficient (x + y).coef 0 k = traceCoefficient x.coef 0 k + traceCoefficient y.coef 0 k
        rw [traceCoefficient_zero_eq_sum, traceCoefficient_zero_eq_sum, traceCoefficient_zero_eq_sum, Modes.coef_add]
        exact (summable_line x hs k).tsum_add (summable_line y hs k)
      map_smul' c x := by
        ext k
        change traceCoefficient (c • x).coef 0 k = c • traceCoefficient x.coef 0 k
        rw [traceCoefficient_zero_eq_sum, traceCoefficient_zero_eq_sum, Modes.coef_smul]
        exact (summable_line x hs k).tsum_const_smul c }
    4 (fun u => norm_trace u hs)

end Line

/-! ## Normal series differentiation -/

section Normal

/-- n-th term of the normal series. -/
private def wave (u : P → E) (k : K) (n : ℤ) (t : ℝ) :=
  Real.cos (2 * π * (n : ℝ) * t) • u (prependNormal n k) -
    Real.sin (2 * π * (n : ℝ) * t) • u (-(prependNormal n k))

private def bound (u : P → E) (k : K) (n : ℤ) :=
  ‖u (prependNormal n k)‖ + ‖u (-(prependNormal n k))‖

omit [FiniteDimensional ℝ E] in
private lemma wave_le (u : P → E) (k : K) (n : ℤ) (t : ℝ) :
    ‖wave u k n t‖ ≤ bound u k n := by
  rw [wave, bound]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

variable (u : Modes (Fin 4) E s)

omit [FiniteDimensional ℝ E] in
private lemma summable_bound (hs : 1 ≤ s) (k : K) : Summable (bound u.coef k) := by
  have h := summable_norm_line (Modes.reflFreq u) hs k
  rw [Modes.coef_reflFreq] at h
  exact (summable_norm_line u hs k).add h

private lemma summable_wave (hs : 1 ≤ s) (k : K) (t : ℝ) :
    Summable (fun n => wave u.coef k n t) :=
  (summable_bound u hs k).of_norm_bounded fun _ => wave_le ..

private lemma continuous_row (hs : 1 ≤ s) (k : K) : Continuous (row u.coef k) :=
  continuous_tsum (f := wave u.coef k) (fun n => by unfold wave; fun_prop)
    (summable_bound u hs k) (wave_le _ _)

omit [FiniteDimensional ℝ E] in
private lemma wave_der {r : ℝ} (hr : r + 1 ≤ s) (k : K) (n : ℤ) (t : ℝ) :
    HasDerivAt (wave u.coef k n) (wave (Modes.derivative hr 0 u).coef k n t) t := by
  have h := (hasDerivAt_id' t).const_mul (2 * π * (n : ℝ))
  have hc := (h.cos.smul_const (u.coef (prependNormal n k))).sub
    (h.sin.smul_const (u.coef (-(prependNormal n k))))
  convert! hc using 1
  simp only [wave, Modes.coef_derivative, Pi.neg_apply, prependNormal, Fin.cons_zero, neg_neg, Int.cast_neg]
  module

private lemma row_der {r : ℝ} (hr : r + 1 ≤ s) (hr' : 1 ≤ r) (k : K) (t : ℝ) :
    HasDerivAt (row u.coef k) (row (Modes.derivative hr 0 u).coef k t) t :=
  hasDerivAt_tsum (g := wave u.coef k) (g' := wave (Modes.derivative hr 0 u).coef k)
    (summable_bound _ hr' k) (wave_der u hr k) (wave_le _ _)
    (summable_wave u (by linarith) k 0) t

end Normal

public theorem hasDerivAt_row (hm : 2 ≤ m) (u : Bulk m E) (k : Fin 3 → ℤ)
    {s : ℝ} (hs : s + 1 ≤ m) (t : ℝ) :
    HasDerivAt (row u.coef k) (row (Modes.derivative hs 0 u).coef k t) t := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h : (1 : ℝ) + 1 ≤ m := by linarith
  have e : (Modes.derivative hs 0 u).coef = (Modes.derivative h 0 u).coef := by
    funext n; rw [Modes.coef_derivative, Modes.coef_derivative]
  rw [e]
  exact row_der u h le_rfl k t

public theorem traceCoefficient_der_normal (hi : i + 1 < m) (u : Bulk m E) {s : ℝ} (hs : s + 1 ≤ m) :
    traceCoefficient (Modes.derivative hs 0 u).coef i = traceCoefficient u.coef (i + 1) := by
  funext k
  have e : deriv (row u.coef k) = row (Modes.derivative hs 0 u).coef k := funext fun t =>
    (hasDerivAt_row (by omega) u k hs t).deriv
  unfold traceCoefficient
  rw [iteratedDeriv_succ', e]

public theorem contDiff_row (hi : i < m) (u : Bulk m E) (k : Fin 3 → ℤ) :
    ContDiff ℝ (i : WithTop ℕ∞) (row u.coef k) := by
  induction i generalizing m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_row u (by exact_mod_cast hi) k
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : (m : ℝ) + 1 ≤ (m + 1 : ℕ) := by simp
      have hd := hasDerivAt_row (by omega) u k hm
      have e : deriv (row u.coef k) = row (Modes.derivative hm 0 u).coef k :=
        funext fun t => (hd t).deriv
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, e]
      exact ⟨fun t => (hd t).differentiableAt, fun h => (WithTop.natCast_ne_top _ h).elim,
        ih (Nat.lt_of_succ_lt_succ hi) _⟩

/-! ## Higher traces -/

public theorem coef_traceL (hi : i < m) (u : Bulk m E) :
    (traceL m i u).coef = traceCoefficient u.coef i := by
  induction i generalizing m with
  | zero =>
    exact coef_traceL_of_exists ⟨traceBase (by exact_mod_cast hi), fun _ => rfl⟩ u
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : (m : ℝ) + 1 ≤ (m + 1 : ℕ) := by simp
      apply coef_traceL_of_exists _ u
      rw [Nat.succ_sub_succ]
      refine ⟨(traceL m i).comp (Modes.derivative hm 0), fun v => ?_⟩
      rw [ContinuousLinearMap.comp_apply, ih (Nat.lt_of_succ_lt_succ hi)]
      exact traceCoefficient_der_normal hi v hm

public theorem traceCoefficient_der_tangent (hi : i + 1 < m) (u : Bulk m E)
    {s : ℝ} (hs : s + 1 ≤ m) (j : Fin 3) (k : Fin 3 → ℤ) :
    traceCoefficient (Modes.derivative hs j.succ u).coef i k =
      -(2 * π * (k j : ℝ)) • traceCoefficient u.coef i (-k) := by
  suffices e : row (Modes.derivative hs j.succ u).coef k =
      fun t => -(2 * π * (k j : ℝ)) • row u.coef (-k) t by
    unfold traceCoefficient
    rw [e, iteratedDeriv_fun_const_smul_field]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  funext t
  change ∑' n, wave (Modes.derivative hs j.succ u).coef k n t =
    -(2 * π * (k j : ℝ)) • ∑' n, wave u.coef (-k) n t
  rw [← (summable_wave u hm (-k) t).tsum_const_smul, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro n
  change wave _ k (-n) t = _
  rw [wave, wave, neg_Ux, neg_neg, neg_Ux, neg_neg, Modes.coef_derivative, Modes.coef_derivative,
    neg_Ux, neg_neg, neg_Ux, neg_neg]
  simp only [prependNormal, Fin.cons_succ, Pi.neg_apply, Int.cast_neg,
    mul_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

public theorem traceCoefficient_map (hi : i < m) (u : Bulk m E) (L : E →L[ℝ] F) (k : Fin 3 → ℤ) :
    traceCoefficient (Modes.map L u).coef i k = L (traceCoefficient u.coef i k) := by
  induction i generalizing m with
  | zero =>
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hi
    rw [traceCoefficient_zero_eq_sum, traceCoefficient_zero_eq_sum, Modes.coef_map, L.map_tsum (summable_line u hm k)]
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : (m : ℝ) + 1 ≤ (m + 1 : ℕ) := by simp
      have e : Modes.derivative hm 0 (Modes.map L u) = Modes.map L (Modes.derivative hm 0 u) := by
        ext n; simp only [Modes.coef_derivative, Modes.coef_map, map_smul]
      rw [← traceCoefficient_der_normal hi _ hm, ← traceCoefficient_der_normal hi _ hm, e]
      exact ih (Nat.lt_of_succ_lt_succ hi) _

public theorem Rapid.traceCoefficient_mem {u : (Fin 4 → ℤ) → E} (hu : RapidDecay u) (i : ℕ) :
    RapidDecay (traceCoefficient u i) := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  let v : Bulk (n + 1 + i) E := ⟨u, hu _⟩
  have h : i < n + 1 + i := by omega
  change WeightedSquareSummable s (traceCoefficient v.coef i)
  rw [← coef_traceL h]
  exact (traceL _ _ v).mem.mono
    (by simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; linarith)

/-! ## Slice formula -/

local notation "T" => UnitAddTorus (Fin 3)

open Yamabe.Manifolds

private lemma cas_ux (n : ℤ) (k : K) (t : ℝ) (y : T) :
    cas (prependNormal n k) (prependNormal (t : UnitAddCircle) y) =
      Real.cos (2 * π * (n : ℝ) * t) * cas k y +
      Real.sin (2 * π * (n : ℝ) * t) * cas (-k) y := by
  obtain ⟨z, rfl⟩ := torusQuotient_surjective y
  have hz : prependNormal (t : UnitAddCircle) (torusQuotient z) = torusQuotient (prependNormal t z) := by
    ext j
    cases j using Fin.cases <;> simp [prependNormal, torusQuotient]
  rw [hz, cas_twrap, cas_twrap, cas_twrap, Fin.sum_univ_succ]
  simp only [prependNormal, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, mul_neg, Real.cos_neg, Real.sin_neg]
  rw [mul_add, ← mul_assoc, Real.cos_add, Real.sin_add]
  ring

omit [FiniteDimensional ℝ E] in
private lemma sum_sym {α : Type*} (e : α ≃ α) {f g : α → E} {a : E}
    (hf : HasSum f a) (hg : Summable g)
    (h : ∀ p, g p + g (e p) = f p + f (e p)) : HasSum g a := by
  obtain ⟨b, hb⟩ := hg
  have hf₂ := hf.add (e.hasSum_iff.mpr hf)
  have hb₂ := hb.add (e.hasSum_iff.mpr hb)
  have he : b + b = a + a := hb₂.unique (hf₂.congr_fun h)
  have eq : b = a := smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
    (by simpa only [two_smul] using he)
  exact eq ▸ hb

private def piece (u : P → E) (y : T) (p : K × ℤ) (t : ℝ) :=
  cas p.1 y • wave u p.1 p.2 t

omit [FiniteDimensional ℝ E] in
private lemma piece_le (u : P → E) (y : T) (p : K × ℤ) (t : ℝ) :
    ‖piece u y p t‖ ≤ 2 * bound u p.1 p.2 := by
  rw [piece, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_cas_le ..) (wave_le ..) (norm_nonneg _) (by norm_num)

private lemma high (hm : 3 ≤ m) : (Fintype.card (Fin 4) : ℝ) / 2 < m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Fintype.card_fin]
  exact lt_of_lt_of_le (by norm_num) hm'

section
variable (hm : 3 ≤ m) (u : Bulk m E)
include hm

omit [FiniteDimensional ℝ E] in
private lemma summable_majorant :
    Summable (fun p : K × ℤ => 2 * bound u.coef p.1 p.2) := by
  have h := u.summable_norm_coef (high hm)
  have h₁ := idx.summable_iff.mpr h
  have h₂ := (idx.trans (Equiv.neg P)).summable_iff.mpr h
  exact (h₁.add h₂).mul_left _

/-- Slice expansion: the terms at paired frequencies `p, -p` resumming to the same
as the corresponding full Hartley series terms. -/
private lemma piece_sum (t : ℝ) (y : T) :
    HasSum (fun p => piece u.coef y p t) (u.eval (prependNormal (t : UnitAddCircle) y)) := by
  let x := prependNormal (t : UnitAddCircle) y
  have h : Summable (fun q => cas q x • u.coef q) := by
    refine ((u.summable_norm_coef (high hm)).mul_left 2).of_norm_bounded fun q => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_cas_le ..) (norm_nonneg _)
  have hf := idx.hasSum_iff.mpr h.hasSum
  refine sum_sym (Equiv.neg _) hf ((summable_majorant hm u).of_norm_bounded
    (fun _ => piece_le ..)) ?_
  rintro ⟨k, n⟩
  change piece u.coef y (k, n) t + piece u.coef y (-k, -n) t =
    cas (prependNormal n k) x • u.coef (prependNormal n k) +
      cas (prependNormal (-n) (-k)) x • u.coef (prependNormal (-n) (-k))
  dsimp only [x, piece, wave]
  rw [cas_ux, cas_ux, neg_Ux, neg_Ux, neg_neg, neg_neg]
  simp only [Int.cast_neg, mul_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  module

private lemma slice_sum (t : ℝ) (y : T) :
    HasSum (fun k => cas k y • row u.coef k t) (u.eval (prependNormal (t : UnitAddCircle) y)) := by
  refine (piece_sum hm u t y).prod_fiberwise fun k => ?_
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  exact (summable_wave u h k t).hasSum.const_smul (cas k y)

private lemma summable_row (t : ℝ) : Summable (fun k => row u.coef k t) := by
  simpa only [cas_zero_arg, one_smul] using (slice_sum hm u t 0).summable

private lemma slice_eval (t : ℝ) (y : T) :
    u.eval (prependNormal (t : UnitAddCircle) y) = synthesize (fun k => row u.coef k t) y :=
  (slice_sum hm u t y).tsum_eq.symm

end

public theorem row_eq_hartleyCoefficient (hm : 3 ≤ m) (u : Bulk m E) (k : Fin 3 → ℤ) (t : ℝ) :
    row u.coef k t = hartleyCoefficient (fun y => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) k := by
  rw [show (fun y => u.eval (prependNormal (t : UnitAddCircle) y)) = _ from funext (slice_eval hm u t),
    hartleyCoefficient_synthesize (summable_row hm u t)]

public theorem eval_traceL_zero (hm : 3 ≤ m) (u : Bulk m E) (y : UnitAddTorus (Fin 3)) :
    (traceL m 0 u).eval y = u.eval (prependNormal 0 y) := by
  rw [Modes.eval, coef_traceL (by omega)]
  unfold traceCoefficient
  simpa using (slice_eval hm u 0 y).symm

public theorem iteratedDerivWithin_hartleyCoefficient (hm : 3 ≤ m) (hi : i < m) (u : Bulk m E)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (h0 : 0 ∈ s)
    (f : ℝ → UnitAddTorus (Fin 3) → E)
    (hf : ∀ᶠ t in 𝓝[s] (0 : ℝ), ∀ y, f t y = u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y))
    (k : Fin 3 → ℤ) :
    iteratedDerivWithin i (fun t => hartleyCoefficient (f t) k) s 0 = traceCoefficient u.coef i k := by
  have he : (fun t => hartleyCoefficient (f t) k) =ᶠ[𝓝[s] 0] row u.coef k := by
    filter_upwards [hf] with t ht
    rw [row_eq_hartleyCoefficient hm, funext ht]
  exact (he.iteratedDerivWithin_eq (he.eq_of_nhdsWithin h0)).trans
    (iteratedDerivWithin_eq_iteratedDeriv hs (contDiff_row hi u k).contDiffAt h0)

/-! ## Smooth case: pointwise derivative -/

private def ray (u : Bulk m E) (y : T) (t : ℝ) :=
  u.eval (prependNormal (t : UnitAddCircle) y)

private lemma deriv_ray (hm : 3 ≤ m) (u : Bulk (m + 1) E)
    (h : (m : ℝ) + 1 ≤ (m + 1 : ℕ)) (y : T) :
    deriv (ray u y) = ray (Modes.derivative h 0 u) y := by
  let v := Modes.derivative h 0 u
  let g := piece u.coef y
  let d := piece v.coef y
  have hu := piece_sum (by omega) u
  have e : ray u y = fun t => ∑' p, g p t := funext fun t => (hu t y).tsum_eq.symm
  rw [e]
  funext t
  have ev : ray v y t = ∑' p, d p t := (piece_sum hm v t y).tsum_eq.symm
  change _ = ray v y t
  rw [ev]
  exact (hasDerivAt_tsum (g := g) (g' := d) (summable_majorant hm v)
    (fun p s => (wave_der u h p.1 p.2 s).const_smul (cas p.1 y)) (piece_le v.coef y)
    (hu 0 y).summable t).deriv

private lemma ray_formula (hi : i + 3 ≤ m) (u : Bulk m E) (y : T) :
    synthesize (traceCoefficient u.coef i) y = iteratedDeriv i (ray u y) 0 := by
  induction i generalizing m with
  | zero =>
    rw [iteratedDeriv_zero]
    unfold traceCoefficient
    simp only [iteratedDeriv_zero]
    exact (slice_eval hi u 0 y).symm
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h : (m : ℝ) + 1 ≤ (m + 1 : ℕ) := by simp
      rw [iteratedDeriv_succ', deriv_ray (by omega) u h,
        ← traceCoefficient_der_normal (by omega) u h]
      exact ih (by omega) _

public theorem synthesize_traceCoefficient (u : Bulk m E) (hu : RapidDecay u.coef)
    (i : ℕ) (y : UnitAddTorus (Fin 3)) :
    synthesize (traceCoefficient u.coef i) y =
      iteratedDeriv i (fun t : ℝ => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) 0 := by
  let v : Bulk (i + 3) E := ⟨_, hu _⟩
  exact ray_formula le_rfl v y

public theorem traceCoefficient_eq_hartleyCoefficient (u : Bulk m E) (hu : RapidDecay u.coef)
    (i : ℕ) :
    traceCoefficient u.coef i =
      hartleyCoefficient (fun y => iteratedDeriv i (fun t : ℝ => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) 0) := by
  rw [← show synthesize (traceCoefficient u.coef i) = _ from funext (synthesize_traceCoefficient u hu i)]
  let v : Modes (Fin 3) E 3 := ⟨_, Rapid.traceCoefficient_mem hu i _⟩
  exact (v.hartleyCoefficient_eval (by norm_num)).symm

end Yamabe.Boundary.TorusJet.JetVanishing

end
end OAI

namespace OAI

public section
open Set Filter Yamabe.Sobolev
open scoped Topology Real

namespace Yamabe.Boundary.TorusJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m i : ℕ}

theorem coef_traceL (hi : i < m) (u : Bulk m E) :
    (traceL m i u).coef = traceCoefficient u.coef i :=
  JetVanishing.coef_traceL hi u

theorem contDiff_row (hi : i < m) (u : Bulk m E) (k : Fin 3 → ℤ) :
    ContDiff ℝ (i : WithTop ℕ∞) (row u.coef k) :=
  JetVanishing.contDiff_row hi u k

theorem hasDerivAt_row (hm : 2 ≤ m) (u : Bulk m E) (k : Fin 3 → ℤ)
    {s : ℝ} (hs : s + 1 ≤ m) (t : ℝ) :
    HasDerivAt (row u.coef k) (row (Modes.derivative hs 0 u).coef k t) t :=
  JetVanishing.hasDerivAt_row hm u k hs t

theorem traceCoefficient_der_normal (hi : i + 1 < m) (u : Bulk m E) {s : ℝ} (hs : s + 1 ≤ m) :
    traceCoefficient (Modes.derivative hs 0 u).coef i = traceCoefficient u.coef (i+1) :=
  JetVanishing.traceCoefficient_der_normal hi u hs

theorem traceCoefficient_der_tangent (hi : i + 1 < m) (u : Bulk m E)
    {s : ℝ} (hs : s + 1 ≤ m) (j : Fin 3) (k : Fin 3 → ℤ) :
    traceCoefficient (Modes.derivative hs j.succ u).coef i k =
      -(2 * π * (k j : ℝ)) • traceCoefficient u.coef i (-k) :=
  JetVanishing.traceCoefficient_der_tangent hi u hs j k

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem traceCoefficient_map (hi : i < m) (u : Bulk m E) (L : E →L[ℝ] F) (k : Fin 3 → ℤ) :
    traceCoefficient (Modes.map L u).coef i k = L (traceCoefficient u.coef i k) :=
  JetVanishing.traceCoefficient_map hi u L k

theorem row_eq_hartleyCoefficient (hm : 3 ≤ m) (u : Bulk m E) (k : Fin 3 → ℤ) (t : ℝ) :
    row u.coef k t = hartleyCoefficient (fun y => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) k :=
  JetVanishing.row_eq_hartleyCoefficient hm u k t

theorem eval_traceL_zero (hm : 3 ≤ m) (u : Bulk m E) (y : UnitAddTorus (Fin 3)) :
    (traceL m 0 u).eval y = u.eval (prependNormal 0 y) :=
  JetVanishing.eval_traceL_zero hm u y

/-- For comparing with a germ represented on a half-collar, take
`s` to be the corresponding closed half-line. -/
theorem iteratedDerivWithin_hartleyCoefficient (hm : 3 ≤ m) (hi : i < m) (u : Bulk m E)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (h0 : 0 ∈ s)
    (f : ℝ → UnitAddTorus (Fin 3) → E)
    (hf : ∀ᶠ t in 𝓝[s] (0 : ℝ), ∀ y, f t y = u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y))
    (k : Fin 3 → ℤ) :
    iteratedDerivWithin i (fun t => hartleyCoefficient (f t) k) s 0 = traceCoefficient u.coef i k :=
  JetVanishing.iteratedDerivWithin_hartleyCoefficient hm hi u hs h0 f hf k

/-! ### Smooth fields -/

theorem RapidDecay.traceCoefficient_mem {u : (Fin 4 → ℤ) → E} (hu : RapidDecay u) (i : ℕ) :
    RapidDecay (traceCoefficient u i) :=
  JetVanishing.Rapid.traceCoefficient_mem hu i

theorem traceCoefficient_eq_hartleyCoefficient (u : Bulk m E) (hu : RapidDecay u.coef) (i : ℕ) :
    traceCoefficient u.coef i =
      hartleyCoefficient (fun y => iteratedDeriv i (fun t : ℝ => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) 0) :=
  JetVanishing.traceCoefficient_eq_hartleyCoefficient u hu i

theorem synthesize_traceCoefficient (u : Bulk m E) (hu : RapidDecay u.coef)
    (i : ℕ) (y : UnitAddTorus (Fin 3)) :
    synthesize (traceCoefficient u.coef i) y =
      iteratedDeriv i (fun t : ℝ => u.eval (prependNormal ((t : ℝ) : UnitAddCircle) y)) 0 :=
  JetVanishing.synthesize_traceCoefficient u hu i y

end Yamabe.Boundary.TorusJet

end

end OAI
