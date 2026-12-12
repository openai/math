module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.GridInterpolation
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.IntegerFamilyBounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import OAI.NumberTheory.Transcendence.Shared.PowerGrade
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# Integral equations for analytic graphs of bounded height

Reciprocal-grid interpolation supplies an integral equation for an analytic
graph whose heights grow at most polynomially in the parameter heights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Metric MvPolynomial Filter Topology GridInterpolation

variable {ι : Type} [Fintype ι]

private abbrev imaginaryUnitHeightCost := heightCost (fun _ : Unit => Complex.I)

private lemma hasBoundedHeightCost_I :
    HasBoundedHeightCost (fun _ : Unit => Complex.I) imaginaryUnitHeightCost := by
  refine hasBoundedHeightCost ((jointDegree_pos_iff_of_finite (Set.finite_range _)).mpr ?_)
  intro _
  exact (IsIntegral.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact
    isIntegral_one.neg)).isAlgebraic

private lemma hasBoundedHeightCost_inv_natCast (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (hm : m ≤ exp r) :
    HasBoundedHeightCost (fun _ : Unit => (m : ℂ)⁻¹) (4 + r) := by
  let n : ℤ := m
  have e : (m : ℂ)⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp [n]
  simp_rw [e]
  have d : jointDegree (fun _ : Unit => algebraMap ℚ ℂ ((n : ℚ)⁻¹)) = 1 :=
    (jointDegree_map (algebraMap ℚ ℂ) (fun _ : Unit => (n : ℚ)⁻¹)).trans (jointDegree_rat _)
  refine (hasBoundedHeightCost (by rw [d]; decide)).mono ?_
  rw [heightCost, d]
  change 3 + ↑(1 : ℕ) + height _ ≤ _
  rw [height_map, height_inv, height_intCast, Nat.cast_one]
  have : log (max 1 ‖n‖) ≤ r := by
    rw [log_le_iff_le_exp (by positivity)]
    exact max_le (one_le_exp hr) (by simpa [n])
  linarith

private lemma exists_gaussianInt_heightBound (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ + 1 ≤ exp r) :
    ∃ w : ℂ, ‖w - z‖ ≤ 1 ∧ HasBoundedHeightCost (fun _ : Unit => w) ((4+r) * ((4+r) * imaginaryUnitHeightCost)) := by
  let a := round z.re
  let b := round z.im
  let w := a + b * Complex.I
  have h : ‖w - z‖ ≤ 1 := by
    rw [norm_sub_rev]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [w,a,b] using ((add_le_add (abs_sub_round z.re) (abs_sub_round z.im)).trans
      (show 1/2 + 1/2 ≤ (1 : ℝ) by norm_num))
  have hn : ‖w‖ ≤ exp r := by linarith [norm_sub_norm_le w z]
  have ha : ‖a‖ ≤ exp r := by simpa [w,Int.norm_eq_abs] using (Complex.abs_re_le_norm w).trans hn
  have hb : ‖b‖ ≤ exp r := by simpa [w,Int.norm_eq_abs] using (Complex.abs_im_le_norm w).trans hn
  exact ⟨w, h, (hasBoundedHeightCost_intCast (fun _ : Unit => a) hr (fun _ => ha)).add
    ((hasBoundedHeightCost_intCast (fun _ => b) hr (fun _ => hb)).mul hasBoundedHeightCost_I)⟩

private def coordinateHeightBound (L : ℝ) := 4 + (2*L + 6)

variable (ι) in
private def tupleHeightBound (L : ℝ) :=
  4 * (coordinateHeightBound L * (coordinateHeightBound L * (coordinateHeightBound L * imaginaryUnitHeightCost) * coordinateHeightBound L)) ^ Nat.card ι

/-- An affine copy of the reciprocal grid in a complex ball has bounded height. -/
private lemma exists_affineEmbedding_reciprocalGrid {H : ℝ} (hH : 0 ≤ H)
    {c : ι → ℂ} (hc : ‖c‖ ≤ exp H) :
    ∃ g : (ι → ℂ) ≃ₜ (ι → ℂ), (∀ x, AnalyticAt ℂ g x) ∧
      Set.MapsTo g (closedBall 0 1) (ball c (exp (-H))) ∧
      ∀ (n : ℕ) L, H ≤ L → log (n + 8 : ℝ) ≤ L → ∀ x, (∀ i, x i ∈ reciprocalGrid n) →
        HasBoundedHeightCost (g x) (tupleHeightBound ι L) := by
  let m := ⌈4 * exp H⌉₊
  have m1 : 4 * exp H ≤ m := Nat.le_ceil _
  have mpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m1
  have mne : (m : ℂ) ≠ 0 := by exact_mod_cast mpos.ne'
  have hh := one_le_exp hH
  have m2 : m * exp H + 1 ≤ exp (2 * H + 6) := by
    rw [two_mul, exp_add, exp_add]
    have : (m : ℝ) < 4 * exp H + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 6) (sq_nonneg (exp H))]
  have choices (i : ι) :=
    exists_gaussianInt_heightBound ((m : ℂ)*c i) (r := 2 * H + 6) (by positivity) (by
      rw [norm_mul, Complex.norm_natCast]
      apply le_trans _ m2
      gcongr
      exact (norm_le_pi_norm c i).trans hc)
  choose w e hw using choices
  let g := (Homeomorph.addLeft w).trans
    (Homeomorph.smulOfNeZero (m : ℂ)⁻¹ (inv_ne_zero mne))
  refine ⟨g, fun x => ?_, ?_, ?_⟩
  · change AnalyticAt ℂ (fun y => (m : ℂ)⁻¹ • (w + y)) x
    have h : AnalyticAt ℂ (fun y => w + y) x := analyticAt_const.add analyticAt_id
    exact h.const_smul (c := (m : ℂ)⁻¹)
  · intro x hx
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (exp_pos _)]
    intro i
    apply lt_of_mul_lt_mul_left _ mpos.le
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    have e' : (m : ℝ) * ‖(g x - c) i‖ ≤ 2 := by
      rw [← Complex.norm_natCast, ← norm_mul]
      change ‖(m : ℂ) * ((m : ℂ)⁻¹ * (w i + x i) - c i)‖ ≤ 2
      rw [mul_sub, mul_inv_cancel_left₀ mne, add_sub_right_comm]
      apply (norm_add_le ..).trans
      exact (add_le_add (e i) ((norm_le_pi_norm x i).trans
        (mem_closedBall_zero_iff.mp hx))).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right e' (by positivity)).trans_lt (by linarith)
  · intro n L hL hlog x hx
    have hLp := hH.trans hL
    have f1 : HasBoundedHeightCost (fun _ : Unit => (m : ℂ)⁻¹) (coordinateHeightBound L) := by
      apply hasBoundedHeightCost_inv_natCast _ (by positivity)
      refine le_trans ?_ (m2.trans (exp_le_exp.mpr (by gcongr)))
      exact (le_mul_of_one_le_right mpos.le hh).trans
        (le_add_of_nonneg_right zero_le_one)
    unfold tupleHeightBound
    refine HasBoundedHeightCost.of_singletons fun i => ?_
    have f2 : HasBoundedHeightCost (fun _ : Unit => w i) (coordinateHeightBound L * (coordinateHeightBound L * imaginaryUnitHeightCost)) := by
      have := hasBoundedHeightCost_I.nonneg
      unfold coordinateHeightBound
      apply (hw i).mono
      gcongr
    have f3 : HasBoundedHeightCost (fun _ : Unit => x i) (coordinateHeightBound L) := by
      obtain ⟨j, ej⟩ := hx i
      rw [← ej]
      apply hasBoundedHeightCost_inv_natCast _ (by positivity)
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity : 0 < (n : ℝ) + 8)).mp
        (hlog.trans (by linarith)))
      push_cast
      gcongr
      exact j.isLt.le
    exact f1.mul (f2.add f3)

variable (ι)

-- One exponent bounds both the graph height and the logarithmic grid height.
private lemma exists_gridHeightBound (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ H : ℕ in atTop, ∀ s : ℕ, H ^ k ≤ s →
      ∃ L : ℝ, H ≤ L ∧ log (gridSize ι (s+1) + 8 : ℝ) ≤ L ∧
        (L + tupleHeightBound ι L)^(m+1) ≤ s := by
  have hb := lt_of_lt_of_le zero_lt_one hasBoundedHeightCost_I.one_le
  have scale {d} {f} (hf : PowerGrade d f) :
      ∃ k, (d = 0 → k = 0) ∧ PowerGrade k (fun n => (f n + tupleHeightBound ι (f n))^(m+1)) := by
    have h4 := PowerGrade.const (show (0 : ℝ) < 4 by norm_num)
    have h6 := PowerGrade.const (show (0 : ℝ) < 6 by norm_num)
    have p := h4.add (((PowerGrade.const zero_lt_two).mul hf).add h6)
    refine ⟨_, ?_, (hf.add (h4.mul
      ((p.mul ((p.mul (p.mul (PowerGrade.const hb))).mul p)).pow _))).pow _⟩
    rintro rfl
    simp
  obtain ⟨k,_,hk⟩ := scale PowerGrade.base
  let J (s : ℕ) := log (gridSize ι (s+1) + 8 : ℝ)
  have hj : PowerGrade 0 J := by
    unfold J gridSize
    push_cast
    refine (((PowerGrade.base.add (PowerGrade.const zero_lt_one)).pow _).add
      (PowerGrade.const (by norm_num))).log ?_
    simp [gridExponent]
    positivity
  have slow : ∀ᶠ s in atTop, (J s + tupleHeightBound ι (J s))^(m+1) ≤ (s : ℝ) := by
    obtain ⟨j, hj', hJ⟩ := scale hj
    exact hJ.le PowerGrade.base (by simp [hj' rfl])
  refine ⟨k.toNat + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr slow,
    hk.le (PowerGrade.power (k.toNat + 1)) (by omega)] with H slow fast s hs
  rcases le_total (H : ℝ) (J s) with h|h
  · exact ⟨_, h, le_rfl, slow s ((Nat.le_self_pow (by omega) H).trans hs)⟩
  · exact ⟨_, le_rfl, h, fast.trans (by exact_mod_cast hs)⟩

variable {ι}

/-- A bounded analytic graph with height growth of polynomial order. -/
structure AnalyticGraphHeightBound (m : ℕ) (H : ℝ) (c : ι → ℂ) (f : (ι → ℂ) → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball c (exp (-H)))
  parameterNorm : ∀ x ∈ ball c (exp (-H)), ‖x‖ ≤ exp H
  valueNorm : ∀ x ∈ ball c (exp (-H)), ‖f x‖ ≤ exp H
  heightBound : ∀ x ∈ ball c (exp (-H)), ∀ r, H ≤ r → HasBoundedHeightCost x r →
    HasBoundedHeightCost (fun _ : Unit => f x) (r ^ m)

/-- A graph of controlled arithmetic complexity and radius has an integral
equation of controlled size. -/
theorem exists_bounded_graphEquation (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (c : ι → ℂ) (f : (ι → ℂ) → ℂ),
      AnalyticGraphHeightBound m H c f →
      ∃ P, P ≠ 0 ∧ IntMvSize ((H : ℝ)^d) ((H : ℝ)^d) P ∧
        ∀ x ∈ ball c (exp (-(H : ℝ))), aeval (fun i => Option.elim i (f x) x) P = 0 := by
  obtain ⟨k,hk,sch⟩ := exists_gridHeightBound ι m
  refine ⟨k * (degreeExponent ι + 1), ?_⟩
  filter_upwards [sch, eventually_forall_ge_atTop.mpr (exists_polynomial_eventually_aeval_eq_zero ι)]
    with H plan main c f h
  have kH := Nat.le_self_pow hk.ne' H
  obtain ⟨g,ag,maps,gv⟩ := exists_affineEmbedding_reciprocalGrid (Nat.cast_nonneg H)
    (h.parameterNorm _ (mem_ball_self (exp_pos _)))
  let F := fun x i => Option.elim i (f x) x
  have a (i) : AnalyticOnNhd ℂ (fun x => F x i) (ball c (exp (-(H : ℝ)))) := by
    cases i with
    | none => exact h.analytic
    | some i => exact fun x _ => ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)).analyticAt x
  refine (main _ kH (F ∘ g)
    (fun x hx => (AnalyticAt.pi (fun i => a i _ (maps hx))).comp (ag x)) ?hb ?hl).elim ?finish
  case finish =>
    rintro P ⟨hne,hp,hz⟩
    rw [pow_mul, ← Nat.cast_pow]
    have eqn := (AnalyticOnNhd.aeval_mvPolynomial a P)
    have he : (fun x => aeval (F x) P) =ᶠ[𝓝 (g 0)] 0 := by
      rw [← g.map_nhds_eq]
      exact hz
    refine ⟨P,hne,hp, fun x hx => eqn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected
      (maps (mem_closedBall_self zero_le_one)) he hx⟩
  · intro x hx
    apply le_trans _ (exp_le_exp.mpr (Nat.cast_le.mpr kH))
    rw [pi_norm_le_iff_of_nonneg (exp_pos _).le]
    rintro (_ | i)
    · exact h.valueNorm _ (maps hx)
    · exact (norm_le_pi_norm (g x) i).trans (h.parameterNorm _ (maps hx))
  · intro s hs x hx
    obtain ⟨L,l,e,hL⟩ := plan s hs
    have hc : x ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (norm_le_of_mem_reciprocalGrid (hx i)).trans (by norm_num)
    have hg := gv _ L l e x hx
    have hg' := hg.mono (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans l))
    have hh := h.heightBound _ (maps hc) _ (l.trans (le_add_of_nonneg_right hg.nonneg)) hg'
    rw [pow_succ'] at hL
    exact (hg'.option hh).mono hL

/-- Qualitative germ consequence. -/
theorem exists_graphEquation_germ {c : ι → ℂ} {f : (ι → ℂ) → ℂ}
    (ha : AnalyticAt ℂ f c) {m : ℕ} {S : ℝ}
    (hl : ∀ᶠ x in 𝓝 c, ∀ r, S ≤ r → HasBoundedHeightCost x r →
      HasBoundedHeightCost (fun _ : Unit => f x) (r ^ m)) :
    ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧
      ∀ᶠ x in 𝓝 c, aeval (fun i => Option.elim i (f x) x) P = 0 := by
  obtain ⟨B,hB⟩ := exists_gt (max ‖c‖ ‖f c‖)
  have be : ∀ᶠ x in 𝓝 c, max ‖x‖ ‖f x‖ ≤ B :=
    (continuousAt_id.norm.max ha.continuousAt.norm).eventually (ge_mem_nhds hB)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (be.and hl))
  have co : ∀ᶠ H : ℕ in atTop, AnalyticGraphHeightBound m H c f := by
    have b : ∀ᶠ H : ℕ in atTop, B ≤ exp H :=
      (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop _)
    have e : ∀ᶠ H : ℕ in atTop, exp (-(H : ℝ)) ≤ ε :=
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
        (ge_mem_nhds hε)
    filter_upwards [b, e, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop S)]
      with H b e hs
    have g {x} (hx : x ∈ ball c (exp (-(H : ℝ)))) := h ((mem_ball.mp hx).trans_le e)
    exact {
      analytic := fun _ hx => (g hx).1
      parameterNorm := fun _ hx => (le_max_left ..).trans ((g hx).2.1.trans b)
      valueNorm := fun _ hx => (le_max_right ..).trans ((g hx).2.1.trans b)
      heightBound := fun _ hx r hr => (g hx).2.2 r (hs.trans hr) }
  obtain ⟨_,eqn⟩ := exists_bounded_graphEquation ι m
  obtain ⟨H,hc,hq⟩ := (co.and eqn).exists
  obtain ⟨P,hne,-,hp⟩ := hq c f hc
  exact ⟨P,hne, eventually_nhds_iff.mpr ⟨_,exp_pos _,fun x hx => hp x hx⟩⟩

end OAI.NumberTheory.Transcendence.Arith
