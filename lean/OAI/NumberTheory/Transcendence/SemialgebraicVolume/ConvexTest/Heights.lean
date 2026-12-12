module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.Certificates
public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.AnalyticTests
import OAI.NumberTheory.Transcendence.SemialgebraicVolume.RealBoxes
import OAI.NumberTheory.Transcendence.Geo.SA.Points
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Certified heights from global tests

We bound a semialgebraic integrand and its second derivatives in the cube
variables by a polynomial in the real parameters. The integrand is jointly
analytic near the product of the parameter space and the closed cube.
A quadratic perturbation then converts a global test into a certified height.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest

open Set Geo

section Growth

open scoped MvPolynomialNorm
open Polynomial

-- The specialization hom at a natural-number radius.
private def rad (n : ℕ) : MvPolynomial Unit ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun _ => n)

private lemma rad_le (p : MvPolynomial Unit ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, ‖rad n p‖ ≤ (2 + n : ℝ)^N := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ‖p‖ (show (1:ℝ) < 2 by norm_num)
  refine ⟨N + p.totalDegree, fun n => ?_⟩
  rw [pow_add]
  exact (MvPolynomial.norm_eval₂Hom_le_pow
    (φ := Int.castRingHom ℝ) (x := fun _ => n)
    (by simp [Int.norm_eq_abs]) (show (1:ℝ) ≤ 2+n by linarith)
    (fun _ => by rw [Real.norm_natCast]; linarith) p).trans
      (mul_le_mul_of_nonneg_right
        (hN.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)) (by positivity))

private lemma rad_ge {p : MvPolynomial Unit ℤ} {n : ℕ} (h : rad n p ≠ 0) :
    1 ≤ ‖rad n p‖ := by
  have e : rad n = (Int.castRingHom ℝ).comp (MvPolynomial.eval (fun _ => n)) := by
    ext <;> simp [rad]
  rw [e, RingHom.comp_apply, Int.coe_castRingHom] at h ⊢
  rw [Real.norm_eq_abs]
  beta_reduce
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp h)

private lemma root {P : Polynomial ℝ} {r B : ℝ} (hr : P.IsRoot r) (hp : P ≠ 0)
    (lower : 1 ≤ ‖P.leadingCoeff‖) (upper : ∀ i, ‖P.coeff i‖ ≤ B) :
    |r| < B+1 := by
  let b : NNReal := ⟨B,(norm_nonneg _).trans (upper 0)⟩
  have h : P.cauchyBound ≤ b+1 := by
    unfold Polynomial.cauchyBound
    gcongr
    refine le_trans (div_le_self (by positivity) (show (1 : NNReal) ≤ nnnorm P.leadingCoeff from lower)) ?_
    apply Finset.sup_le
    exact fun i _ => upper i
  exact NNReal.coe_lt_coe.mpr ((hr.norm_lt_cauchyBound hp).trans_le h)

/-- At natural values a semialgebraic function is polynomially bounded. -/
lemma nat_growth [SA.QE] {f : ℝ → ℝ} (hf : SA ∅ f) :
    ∃ N : ℕ, ∀ n : ℕ, |f n| < (2 + n : ℝ)^N + 1 := by
  classical
  have hg : SA ∅ (fun x : (univ : Set (Unit → ℝ)) => f (x.1 ())) := by sadef
  obtain ⟨s,hs⟩ := hg.polynomial_tests (Int.castRingHom ℝ) (by simp)
  choose d hd using rad_le
  let t := s.biUnion (fun P => P.coeffs)
  refine ⟨t.sup d, fun n => ?_⟩
  obtain ⟨P,hp,h,eq⟩ := hs ⟨fun _ => n, trivial⟩
  have hr : (P.map (rad n)).IsRoot (f n) := (eval_map ..).trans eq
  refine root hr h ?_ (fun i => ?_)
  · have h' : (P.map (rad n)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h
    rw [leadingCoeff, coeff_map] at h' ⊢
    exact rad_ge h'
  · rw [coeff_map]
    by_cases e : P.coeff i = 0
    · rw [e, map_zero, norm_zero]
      positivity
    · have m : P.coeff i ∈ t :=
        Finset.mem_biUnion.mpr ⟨_, hp, coeff_mem_coeffs e⟩
      exact (hd _ n).trans (pow_le_pow_right₀ (by linarith) (Finset.le_sup m))

end Growth

variable {ι : Type} [Fintype ι]

/-- Shape of majorant. -/
@[expose] def majorant {R : Type} [CommSemiring R] (N : ℕ) (x : ι → R) :=
  (4 + ∑ i, x i ^ 2)^N + 1

lemma majorant_pos (N : ℕ) (x : ι → ℝ) : 0 < majorant N x := by
  unfold majorant; positivity

private lemma norm_sq_le (x : ι → ℝ) : ‖x‖^2 ≤ ∑ i, x i^2 := by
  rw [← Real.le_sqrt (by positivity) (by positivity),
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.le_sqrt (by positivity) (by positivity), Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => x i^2) (by intros; positivity) (Finset.mem_univ i)

/-- Majorize a continuous semialgebraic function on the product with
a compact set. -/
lemma majorize [SA.QE] {X : Type} [TopologicalSpace X] [SACoord X] [SAObject ∅ X]
    {K : Set X} (hK : IsCompact K) (ne : K.Nonempty) (sK : SA ∅ (fun x => x ∈ K))
    {f : (ι → ℝ) × X → ℝ} (sf : SA ∅ f) (cf : ContinuousOn f (univ ×ˢ K)) :
    ∃ N : ℕ, ∀ x y, y ∈ K → f (x,y) < majorant N x := by
  let U (r : ℝ) := Metric.closedBall (0 : ι → ℝ) |r| ×ˢ K
  have ex (r : ℝ) : ∃ z ∈ U r, IsMaxOn f (U r) z :=
    ((isCompact_closedBall _ _).prod hK).exists_isMaxOn
      (.prod ⟨_, Metric.mem_closedBall_self (abs_nonneg _)⟩ ne)
      (cf.mono (prod_mono (subset_univ _) Subset.rfl))
  choose z hz hmax using ex
  have sg : SA ∅ (fun r => f (z r)) := by
    refine SA.of_iff (fun r a => (∃ b ∈ U r, f b = a) ∧ ∀ b ∈ U r, f b ≤ a) ?_ ?_
    · simp only [U, mem_prod, Metric.mem_closedBall, dist_zero_right]
      sadef
    · intro r a
      constructor
      · rintro rfl; exact ⟨⟨_, hz r, rfl⟩, fun _ hb => hmax r hb⟩
      · rintro ⟨⟨_,hb,rfl⟩,h⟩
        exact le_antisymm (h _ (hz r)) (hmax r hb)
  obtain ⟨N,hN⟩ := nat_growth sg
  refine ⟨N, fun x y hy => ?_⟩
  let n := ⌈‖x‖⌉₊
  have h : (x,y) ∈ U n :=
    ⟨Metric.mem_closedBall.mpr (by simpa [n] using Nat.le_ceil ‖x‖), hy⟩
  apply lt_of_le_of_lt ((hmax n h).trans (le_abs_self _))
  apply (hN n).trans_le
  unfold majorant
  gcongr ?_ ^ _ + _
  linarith only [sq_nonneg (‖x‖ - 1/2), norm_sq_le x,
    Nat.ceil_lt_add_one (norm_nonneg x)]

variable {d : ℕ}

private lemma sa_deriv {X : Type} [SACoord X] {f : X → ℝ → ℝ} {t : X → ℝ}
    (hf : SA ∅ (fun z : X × ℝ => f z.1 z.2)) (ht : SA ∅ t) :
    SA ∅ (fun x => deriv (f x) (t x)) := by
  refine SA.of_iff (fun x y => HasDerivAt (f x) y (t x) ∨
    ((¬ ∃ r, HasDerivAt (f x) r (t x)) ∧ y = 0)) ?_ ?_
  · simp only [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds,
      mem_compl_iff, mem_singleton_iff]
    sadef
  · intro x y
    constructor
    · rintro rfl
      by_cases h : DifferentiableAt ℝ (f x) (t x)
      · exact .inl h.hasDerivAt
      · exact .inr ⟨fun ⟨_, hr⟩ => h hr.differentiableAt, deriv_zero_of_not_differentiableAt h⟩
    · rintro (h|⟨h,rfl⟩)
      · exact h.deriv
      · exact deriv_zero_of_not_differentiableAt fun hd => h ⟨_,hd.hasDerivAt⟩

private def action (f : (ι → ℝ) × Vec d → ℝ) (z : (ι → ℝ) × Vec d × Vec d) : ℝ :=
  second (fun t => f (z.1,t)) z.2.1 z.2.2

omit [Fintype ι] in
private lemma sa_action {f : (ι → ℝ) × Vec d → ℝ} (sf : SA ∅ f) : SA ∅ (action f) := by
  unfold action second
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact sa_deriv (sa_deriv (by sadef) (by sadef)) (by sadef)

private lemma cont_action {f : (ι → ℝ) × Vec d → ℝ}
    {z : (ι → ℝ) × Vec d × Vec d} (h : AnalyticAt ℝ f (z.1,z.2.1)) :
    ContinuousAt (action f) z := by
  let x (y : (ι → ℝ) × Vec d × Vec d) := (y.1,y.2.1)
  let v (y : (ι → ℝ) × Vec d × Vec d) := ((0 : ι → ℝ), y.2.2)
  have cx : ContinuousAt x z := by unfold x; fun_prop
  have cv : ContinuousAt v z := by unfold v; fun_prop
  change AnalyticAt ℝ f (x z) at h
  apply (((h.fderiv.fderiv.continuousAt.comp cx).clm_apply cv).clm_apply cv).congr
  filter_upwards [cx.eventually h.eventually_analyticAt] with y hy
  change fderiv ℝ (fderiv ℝ f) (x y) (v y) (v y) = _
  rw [← second_eq hy]
  simp [action, second, x, v]

private lemma scale_action {f : Vec d → ℝ} {t : Vec d} (hf : AnalyticAt ℝ f t)
    {M : ℝ} (hM : 0 ≤ M) (b : ∀ v, ‖v‖ ≤ 1 → |second f t v| ≤ M) (v : Vec d) :
    |second f t v| ≤ M * ∑ i, v i^2 := by
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    by_cases h : v = 0
    · simp [w, h]
    · simp [w, norm_smul, h]
  have e : ‖v‖ • w = v := by
    by_cases h : v = 0
    · simp [w, h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have q : second f t v = ‖v‖^2 * second f t w := by
    conv_lhs => rw [← e]
    rw [second_eq hf, second_eq hf]
    simp [sq, mul_assoc]
  rw [q, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul (b _ hw) (norm_sq_le v) (sq_nonneg _) hM

/-- A satisfactory bound for use in the perturbation. -/
@[expose] def Majorizes (M : ℝ) (f : Vec d → ℝ) : Prop :=
  ∀ t ∈ Icc 0 1, |f t| < M ∧ ∀ v, |second f t v| ≤ M * ∑ i, v i^2

/-- A single positive polynomial majorant for values and Hessians
on every slice. -/
lemma majorize_second [SA.QE] {f : (ι → ℝ) × Vec d → ℝ} (sf : SA ∅ f)
    (af : AnalyticOnNhd ℝ f (univ ×ˢ Icc 0 1)) :
    ∃ N : ℕ, ∀ x, Majorizes (majorant N x) (fun t => f (x,t)) := by
  let K : Set (Vec d × Vec d) := Icc 0 1 ×ˢ Metric.closedBall 0 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have vk : (0 : Vec d) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self (by norm_num)
  have ne : K.Nonempty := ⟨(0,0), left_mem_Icc.mpr zero_le_one, vk⟩
  have sk : SA ∅ (fun y => y ∈ K) := by
    simp only [K, mem_prod, mem_Icc, Metric.mem_closedBall]
    sadef
  let g (z : (ι → ℝ) × Vec d × Vec d) := max |f (z.1,z.2.1)| |action f z|
  have sg : SA ∅ g := by
    have := sa_action sf
    unfold g; sadef
  have cg : ContinuousOn g (univ ×ˢ K) :=
    ContinuousOn.sup (af.continuousOn.comp (continuousOn_fst.prodMk continuousOn_snd.fst)
      (fun _ h => ⟨h.1,h.2.1⟩)).abs
      (fun _ h => ((cont_action (af _ ⟨h.1,h.2.1⟩)).abs).continuousWithinAt)
  obtain ⟨N,hN⟩ := majorize hk ne sk sg cg
  refine ⟨N, fun x t ht =>
    ⟨(max_lt_iff.mp (hN x (t,0) ⟨ht,vk⟩)).1, ?_⟩⟩
  have a : AnalyticAt ℝ (fun u => f (x,u)) t :=
    (af (x,t) ⟨trivial, ht⟩).comp (analyticAt_const.prod analyticAt_id)
  exact scale_action a (majorant_pos _ _).le fun v hv =>
    (max_lt_iff.mp (hN x (t,v) ⟨ht, Metric.mem_closedBall.mpr (by simpa using hv)⟩)).2.le

/-! ## The perturbation and its integral -/

open MeasureTheory

section Slice

private def base {R : Type} [Field R] (t : Fin d → R) : R :=
  7/12 - (∑ i, (t i - 1/2)^2) / (d:R)

private lemma analyticAt_base {R : Type} [NontriviallyNormedField R] (t : Fin d → R) :
    AnalyticAt R base t :=
  analyticAt_const.sub ((Finset.analyticAt_fun_sum _ fun i _ =>
    ((analyticAt_pi_iff.mp analyticAt_id i).sub analyticAt_const).pow 2).div_const)

private lemma mean_sq (i : Fin d) :
    (∫ t : Vec d in Icc 0 1, (t i - 1/2)^2) = 1/12 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  have c : Continuous (fun x : ℝ => (x - 1/2)^2) := by fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => (y - 1/2)^3 / 3) ((x - 1/2)^2) x := by
    convert! (((hasDerivAt_id' x).sub_const (1/2)).pow 3).div_const 3 using 1
    ring
  rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply, Pi.one_apply]
  rw [integral_comp_eval (i := i) (μ := fun _ => volume.restrict (Icc (0:ℝ) 1))
      (f := fun x : ℝ => (x - 1/2)^2) c.aestronglyMeasurable, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (c.intervalIntegrable ..)]
  norm_num

private lemma mean_base (hd : 1 ≤ d) : (∫ t : Vec d in Icc 0 1, base t) = 1/2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have sqble (i : Fin d) : Integrable (fun t : Vec d => (t i - 1/2)^2)
      (volume.restrict (Icc 0 1)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  unfold base
  rw [integral_sub (continuousOn_const.integrableOn_compact isCompact_Icc)
    ((integrable_finsetSum _ (fun i _ => sqble i)).div_const _),
    integral_div (d:ℝ), integral_finsetSum _ (fun i _ => sqble i),
    setIntegral_const, Measure.real, volume_cube]
  simp only [mean_sq, ENNReal.toReal_one, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma second_sq (x v : ℝ) :
    iteratedDeriv 2 (fun s => (x + s*v - 1/2)^2) 0 = 2 * v^2 := by
  have h (s : ℝ) : HasDerivAt (fun a => x + a*v - 1/2) v s := by
    simpa using ((((hasDerivAt_id' s).mul_const v).const_add x).sub_const (1/2))
  have h' : deriv (fun a => (x + a*v - 1/2)^2) = fun s => 2 * (x + s*v - 1/2) * v :=
    funext fun s => by simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using ((h s).fun_pow 2).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h', (((h 0).const_mul _).mul_const _).deriv]
  ring

private lemma ideriv_div (f : ℝ → ℝ) (r : ℝ) :
    iteratedDeriv 2 (fun s => f s / r) 0 = iteratedDeriv 2 f 0 / r := by
  simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field]

private lemma second_base (t v : Vec d) :
    second base t v = -(2 * ∑ i, v i^2) / d := by
  simp only [second, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [iteratedDeriv_const_sub (by decide), iteratedDeriv_neg, ideriv_div,
    iteratedDeriv_fun_sum (f := fun i s => (t i + s*v i - 1/2)^2)
      (fun _ _ => by fun_prop)]
  simp only [second_sq, Finset.mul_sum, neg_div]

private lemma range_base (hd : 1 ≤ d) {t : Vec d} (ht : t ∈ Icc 0 1) :
    base t ∈ Icc (1/3) (7/12) := by
  have h : (∑ i, (t i - 1/2)^2) / (d:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (show 0 < (d:ℝ) by exact_mod_cast hd)]
    calc
      _ ≤ ∑ _ : Fin d, (1/4:ℝ) := Finset.sum_le_sum fun i _ => by
        obtain ⟨a,b⟩ := mem_cube.mp ht i
        nlinarith
      _ = _ := by simp [mul_comm]
  unfold base
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

private def perturb (f : Vec d → ℝ) (M : ℝ) (t : Vec d) :=
  base t - f t / (12*d*M)

private lemma analytic_perturb {f : Vec d → ℝ} (af : AnalyticOnNhd ℝ f (Icc 0 1)) (M : ℝ) :
    AnalyticOnNhd ℝ (perturb f M) (Icc 0 1) :=
  fun t ht => (analyticAt_base t).sub (af t ht).div_const

private lemma second_perturb {f : Vec d → ℝ} {t : Vec d} (af : AnalyticAt ℝ f t)
    (M : ℝ) (v : Vec d) :
    second (perturb f M) t v = -(2 * ∑ i, v i^2) / d - second f t v / (12*d*M) := by
  rw [← second_base]
  let L (s : ℝ) := t + s • v
  have aL : AnalyticAt ℝ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have a : AnalyticAt ℝ (base ∘ L) 0 := (analyticAt_base _).comp aL
  have b : AnalyticAt ℝ (fun s => f (L s) / (12*d*M)) 0 :=
    ((show AnalyticAt ℝ f (L 0) by simpa [L]).comp aL).div_const
  unfold second
  rw [← ideriv_div]
  exact iteratedDeriv_sub a.contDiffAt b.contDiffAt

private lemma bounds_perturb (hd : 1 ≤ d) {M : ℝ} (m : 0 < M)
    {f : Vec d → ℝ} (af : AnalyticOnNhd ℝ f (Icc 0 1)) (hf : Majorizes M f) :
    TestBounds (perturb f M) := by
  intro t ht
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := zero_lt_one.trans_le d1
  obtain ⟨val,act⟩ := hf t ht
  obtain ⟨lo,hi⟩ := range_base hd ht
  have h : |f t / (12*d*M)| < 1/12 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 12*d*M), div_lt_iff₀ (by positivity)]
    apply val.trans_le
    calc
      _ ≤ (d:ℝ)*M := le_mul_of_one_le_left m.le d1
      _ = _ := by ring
  refine ⟨by unfold perturb; linarith [abs_lt.mp h],
    by unfold perturb; linarith [abs_lt.mp h], fun v => ?_⟩
  have p : 0 ≤ M * ∑ i, v i^2 := by positivity
  rw [second_perturb (af t ht)]
  field_simp
  linarith only [p, (abs_le.mp (act v)).1]

/-- A slice of the perturbation cuts out a body with volume ≤ half;
exactly half iff the prescribed square vanishes. -/
private lemma vol_perturb (hd : 1 ≤ d) {M : ℝ} (m : 0 < M)
    {f : Vec d → ℝ} (af : AnalyticOnNhd ℝ f (Icc 0 1)) (hf : Majorizes M f)
    {x : ℝ} (mean : (∫ t in Icc 0 1, f t) = x^2) :
    volume (region (perturb f M)) ≤ 1/2 ∧
    (volume (region (perturb f M)) = 1/2 ↔ x = 0) := by
  have ab : AnalyticOnNhd ℝ base (Icc (0 : Vec d) 1) := fun t _ => analyticAt_base t
  rw [volume_region (analytic_perturb af M) (bounds_perturb hd m af hf), ← ofReal_half]
  unfold perturb
  rw [integral_sub (ab.continuousOn.integrableOn_compact isCompact_Icc)
    ((af.continuousOn.integrableOn_compact isCompact_Icc).div_const _),
    mean_base hd, integral_div, mean]
  rcases eq_or_ne x 0 with e | e
  · simp [e]
  · have d0 : (0:ℝ) < d := by exact_mod_cast hd
    have h : ENNReal.ofReal (1/2 - x^2 / (12*d*M)) < ENNReal.ofReal (1/2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (sub_lt_self _ (by positivity))
    exact ⟨h.le, iff_of_false h.ne e⟩

end Slice

/-! ## From a global test kernel to a height with unrestricted parameters -/

private def realPart (G : (ι → ℂ) × CVec d → ℂ) (z : (ι → ℝ) × Vec d) : ℝ :=
  (G (cplx z.1, cplx z.2)).re

private lemma square_integral {f : (ι → ℝ) → ℝ} (hf : GlobalBox f) :
    ∃ (d : ℕ) (G : (ι → ℂ) × CVec d → ℂ), 1 ≤ d ∧ SA ∅ G ∧
      (∀ x t, t ∈ Icc 0 1 → AnalyticAt ℂ G (cplx x,cplx t)) ∧
      ∀ x, (∫ t in Icc 0 1, realPart G (x,t)) = f x ^ 2 := by
  obtain ⟨g, hb, e⟩ := hf.sq
  -- Pad the integration dimension to be positive.
  obtain ⟨d, G, hd, hG⟩ :
      ∃ (d : ℕ) (G : (ι → ℂ) × CVec d → ℂ), 1 ≤ d ∧ Rep (range cplx) g G := by
    obtain ⟨n, _, h⟩ := hb
    exact ⟨_, _, Fintype.card_pos, (h.inl Unit).reindex (Fintype.equivFin _)⟩
  have a (x) (t) (ht : t ∈ Icc 0 1) : AnalyticAt ℂ G (cplx x,cplx t) :=
    hG.2.1 _ ⟨mem_range_self _, cplx_ccube ht⟩
  refine ⟨d, G, hd, hG.1, a, fun x => ?_⟩
  have c : ContinuousOn (fun t => G (cplx x,cplx t)) (Icc 0 1) :=
    fun t ht => ((a x t ht).continuousAt.comp (f := fun t => (cplx x,cplx t))
      (continuousAt_const.prodMk continuous_cplx.continuousAt)).continuousWithinAt
  refine (integral_re (c.integrableOn_compact isCompact_Icc)).trans ?_
  change (quad (fun t => G (cplx x,t))).re = _
  rw [← hG.eq (mem_range_self x), e, Complex.ofReal_re]

private def liftHeight (G : (ι → ℂ) × CVec d → ℂ) (N : ℕ)
    (z : (ι → ℂ) × CVec d) : ℂ :=
  base z.2 - G z / (12*(d:ℂ)*majorant N z.1)

private lemma majorant_cplx (N : ℕ) (x : ι → ℝ) :
    majorant N (cplx x) = ((majorant N x : ℝ) : ℂ) := by simp [majorant, cplx]

private lemma realPart_lift (G : (ι → ℂ) × CVec d → ℂ) (N : ℕ) (x : ι → ℝ) :
    (fun t => realPart (liftHeight G N) (x,t)) =
      perturb (fun t => realPart G (x,t)) (majorant N x) := by
  funext t
  have e : base (cplx t) = ((base t : ℝ) : ℂ) := by simp [base, cplx]
  have m : 12*(d:ℂ)*majorant N (cplx x) = ((12*d*majorant N x : ℝ):ℂ) := by
    simp [majorant_cplx]
  simp only [perturb, realPart, liftHeight, e, m, Complex.sub_re,
    Complex.ofReal_re, Complex.div_ofReal_re]

private lemma analyticAt_lift {G : (ι → ℂ) × CVec d → ℂ} {x : ι → ℝ} {t : Vec d}
    (hd : 1 ≤ d) (h : AnalyticAt ℂ G (cplx x,cplx t)) (N : ℕ) :
    AnalyticAt ℂ (liftHeight G N) (cplx x,cplx t) := by
  have a : AnalyticAt ℂ (majorant N) (cplx x) :=
    ((analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.mp analyticAt_id i).pow 2)).pow N).add analyticAt_const
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast show d ≠ 0 by omega
  have nz : majorant N (cplx x) ≠ 0 := by
    rw [majorant_cplx]
    exact_mod_cast (majorant_pos N x).ne'
  exact ((analyticAt_base _).comp analyticAt_snd).sub
    (h.div (analyticAt_const.mul (a.comp_of_eq analyticAt_fst rfl))
      (mul_ne_zero (mul_ne_zero (by norm_num) dn) nz))

private lemma build [SA.QE] {f : (ι → ℝ) → ℝ} (hf : GlobalBox f) :
    ∃ (d : ℕ) (H : (ι → ℂ) × CVec d → ℂ), 1 ≤ d ∧ SA ∅ H ∧
      ∀ x,
        (∀ t ∈ Icc 0 1, AnalyticAt ℂ H (cplx x,cplx t)) ∧
        TestBounds (fun t => realPart H (x,t)) ∧
        volume (region (fun t => realPart H (x,t))) ≤ 1/2 ∧
        (volume (region (fun t => realPart H (x,t))) = 1/2 ↔ f x = 0) := by
  obtain ⟨d,G,hd,sG,aG,mG⟩ := square_integral hf
  have s : SA ∅ (realPart G) := by
    unfold realPart cplx
    sadef
  have a : AnalyticOnNhd ℝ (realPart G) (univ ×ˢ Icc 0 1) :=
    fun z hz => (Complex.reCLM.analyticAt _).comp
      ((aG z.1 z.2 hz.2).restrictScalars.comp
        (f := fun z : (ι → ℝ) × Vec d => (cplx z.1,cplx z.2))
        ((analyticAt_cplx.comp analyticAt_fst).prod (analyticAt_cplx.comp analyticAt_snd)))
  obtain ⟨N,hN⟩ := majorize_second s a
  refine ⟨d, liftHeight G N, hd, ?_, fun x => ⟨fun t ht =>
    analyticAt_lift hd (aG x t ht) _, ?_⟩⟩
  · unfold liftHeight base majorant
    sadef
  · have ax : AnalyticOnNhd ℝ (fun t => realPart G (x,t)) (Icc 0 1) :=
      a.comp (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ ht => ⟨trivial, ht⟩)
    rw [realPart_lift]
    exact ⟨bounds_perturb hd (majorant_pos _ _) ax (hN x),
      vol_perturb hd (majorant_pos _ _) ax (hN x) (mG x)⟩

/-! ## Bounded witnesses -/

variable {p k : ℕ}

private def blow {R : Type} [Field R] (x : R) : R :=
  (2*x-1) / (x*(1-x))

-- Adapted argument: OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cert/stretch_surj, Eff.QE/surj_unbounded.
private lemma blow_surj (y : ℝ) : ∃ x ∈ Ioo (0:ℝ) 1, blow x = y := by
  let g (x : ℝ) := (2*x-1) - y * (x*(1-x))
  obtain ⟨x,hx,e⟩ := intermediate_value_Ioo (f := g) zero_le_one
    (by unfold g; fun_prop) (show 0 ∈ Ioo (g 0) (g 1) by norm_num [g])
  exact ⟨x,hx,(div_eq_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne').mpr (sub_eq_zero.mp e)⟩

private lemma analyticAt_blow {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℂ blow (x:ℂ) := by
  have h : (x:ℂ)*(1-x) ≠ 0 := by exact_mod_cast (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  exact ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)) h

variable {κ : Type}

private def params {R : Type} [Field R] (j : κ → Fin k)
    (a : Fin p → R) (u : Fin k → R) : Fin p ⊕ κ → R :=
  Sum.elim a (fun i => blow (u (j i)))

private lemma params_real (j : κ → Fin k) (a : Vec p) (u : Vec k) :
    params j (cplx a) (cplx u) = cplx (params j a u) := by
  funext i
  cases i <;> simp [params, blow, cplx]

private lemma params_surj {j : κ → Fin k} (hj : Function.Injective j)
    (a : Vec p) (w : κ → ℝ) :
    ∃ u ∈ witnesses k, params j a u = Sum.elim a w := by
  let b := Function.extend j w (fun _ => 0)
  choose u hu he using fun i => blow_surj (b i)
  refine ⟨u, hu, ?_⟩
  exact congrArg (Sum.elim a) (funext fun i => (he (j i)).trans (hj.extend_apply ..))

private def bundle (j : κ → Fin k) (z : CVec p × CVec k × CVec d) :=
  (params j z.1 z.2.1,z.2.2)

private lemma sa_bundle (j : κ → Fin k) : SA ∅ (bundle (p := p) (d := d) j) := by
  have h : SA ∅ (fun z : CVec p × CVec k × CVec d => params j z.1 z.2.1) := by
    refine SA.pi ?_
    rintro (i|i) <;> simp [params, blow] <;> sadef
  unfold bundle
  sadef

private lemma analyticAt_bundle [Fintype κ] (j : κ → Fin k) (a : Vec p) {u : Vec k}
    (hu : u ∈ witnesses k) (t : Vec d) :
    AnalyticAt ℂ (bundle j) (emb (a,u,t)) := by
  refine (analyticAt_pi_iff.mpr ?_).prod (analyticAt_snd.comp analyticAt_snd)
  rintro (i|i)
  · exact analyticAt_pi_iff.mp analyticAt_fst i
  · exact (analyticAt_blow (hu (j i))).comp_of_eq
      (analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) (j i)) rfl

theorem AllHeights.of_prerequisites [SA.QE] (allTests : AllTests) : AllHeights := by
  intro p φ
  obtain ⟨κ,inst,f,hf,ef⟩ := allTests φ
  obtain ⟨d,H,hd,sH,hH⟩ := build hf
  -- Parametrize the κ coordinates, allowing padding.
  obtain ⟨k,hk,j,hj⟩ : ∃ k, 1 ≤ k ∧ ∃ j : κ → Fin k, Function.Injective j :=
    ⟨_+1, Nat.succ_pos _, Fin.castSucc ∘ Fintype.equivFin κ,
      (Fin.castSucc_injective _).comp (Fintype.equivFin κ).injective⟩
  let H' : Heights p k d := H ∘ bundle j
  have e (a : Vec p) (u : Vec k) (t : Vec d) :
      bundle j (emb (a,u,t)) = (cplx (params j a u), cplx t) := by
    simp only [bundle, emb, params_real]
  have eh (a : Vec p) (u : Vec k) :
      (fun t => height H' (a,u,t)) = (fun t => realPart H (params j a u,t)) := by
    simp only [height, H', Function.comp_apply, e, realPart]
  refine ⟨k,d,H',hk,hd,sH.comp (sa_bundle j), ?_, ?_⟩
  · intro a u hu
    rw [eh]
    exact ⟨fun t ht => ((hH _).1 t ht).comp_of_eq (analyticAt_bundle j a hu t) (e ..),
      (hH _).2.1⟩
  · have eb (a : Vec p) (u : Vec k) :
        body (height H') a u = region (fun t => realPart H (params j a u,t)) :=
      congrArg region (eh a u)
    refine ⟨fun a u _ => ?_, fun a => ?_⟩
    · rw [eb]; exact (hH _).2.2.1
    · simp only [ef, eb, (hH _).2.2.2]
      constructor
      · rintro ⟨w,hw⟩
        obtain ⟨u,hu,eq⟩ := params_surj hj a w
        exact ⟨u,hu,by rw [eq]; exact hw⟩
      · rintro ⟨u,-,hu⟩
        exact ⟨_,hu⟩

end OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest
