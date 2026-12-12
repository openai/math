module

public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Localization.Trim
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Quantitative localization

Complete the kernel construction.

* Path length estimate on the trimmed region, linear in disc depth.
* Test growth bound, analyticity of pushforward, polynomialization.
* Depth cutoff for the packet. Group the finite weights into the
  required path weights.
-/

noncomputable section

open Set Metric Filter
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

namespace Trim

open Disc Poincare

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Two motion lemmas -/

private lemma motion_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hT : 1 ≤ T)
    (bound : ∀ z ∈ D, exp (-(2*T)) ≤ ‖f z‖ ∧ ‖f z‖ ≤ exp (2*T))
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) :
    dist (f z) (f w) ≤ ‖f z‖ / 2 := by
  have fn (u) (hu : u ∈ D) : f u ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (bound u hu).1)
  obtain ⟨g, gd, ge, -⟩ := exists_log one_pos hf fn
  let r := 1 - ‖z‖
  have rp : 0 < r := sub_pos.mpr (mem_D.mp hz)
  rw [dist_comm, dist_eq_norm] at near
  have near' : 100 * ‖w - z‖ ≤ r := by
    refine le_trans ?_ near
    gcongr; linarith
  have map : MapsTo (fun v => v + z) (ball 0 r) D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    exact mem_D.mpr ((norm_add_le v z).trans_lt (lt_sub_iff_add_lt.mp hv))
  have diff : DifferentiableOn ℂ (fun v => g (v + z) - g z) (ball 0 r) :=
    (gd.comp (differentiableOn_id.add_const _) map).sub_const _
  have re (u) (hu : u ∈ D) : -(2*T) ≤ (g u).re ∧ (g u).re ≤ 2*T := by
    simpa [← ge u hu, Complex.norm_exp, Real.exp_le_exp] using bound u hu
  have re' (v) (hv : v ∈ ball 0 r) : (g (v + z) - g z).re ≤ 4*T := by
    rw [Complex.sub_re]
    linarith [(re _ (map hv)).2, (re _ hz).1]
  have lt : ‖w - z‖ < r := by linarith
  have h := Complex.borelCaratheodory_zero (by linarith : 0 < 4*T) diff re' rp
    (mem_ball_zero_iff.mpr lt) (by simp)
  rw [sub_add_cancel] at h
  have le : ‖g w - g z‖ ≤ 1/4 := by
    refine h.trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
    change 100 * T * _ ≤ r at near
    linarith
  have expLe := Complex.norm_exp_sub_one_le (x := g w - g z) (by linarith)
  rw [Complex.exp_sub, ge w hw, ge z hz, div_sub_one (fn z hz), norm_div] at expLe
  rw [dist_comm, dist_eq_norm, div_eq_mul_one_div ‖f z‖, ← div_le_iff₀' (norm_pos_iff.mpr (fn z hz))]
  linarith

private lemma radial (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ D) :
    ∃ g : unitInterval → ℂ, g 0 = 0 ∧ g 1 = z ∧ Continuous g ∧
      (∀ t, g t ∈ D) ∧
      ∀ s t : unitInterval, 200 * T * (depth z * dist s t) ≤ 1 →
        100 * T * dist (g s) (g t) ≤ 1 - ‖g s‖ := by
  obtain ⟨u,un,uz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
    by_cases e : z = 0
    · exact ⟨1, norm_one, by simp [e]⟩
    have h := norm_pos_iff.mpr e
    refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ h.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']
  have dn := depth_nonneg hz
  let e (t : unitInterval) := exp (-(depth z * t))
  let g (t) := (1 - e t) • u
  have ng (t) : ‖g t‖ = 1 - e t := by
    have : e t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg dn (unitInterval.nonneg t)))
    rw [norm_smul, un, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr this)]
  refine ⟨g, by simp [g,e], by
      change (1 - exp (-(depth z * 1))) • u = z
      rw [mul_one, exp_depth hz, sub_sub_cancel, uz], by unfold g e; fun_prop,
    fun t => mem_D.mpr (by rw [ng]; exact sub_lt_self _ (Real.exp_pos _)), ?_⟩
  intro s t h
  let d := depth z * ((s:ℝ) - t)
  have ed : |d| = depth z * dist s t := by
    unfold d
    rw [abs_mul, abs_of_nonneg dn]
    rfl
  rw [← ed] at h
  have h1 : |d| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg d) (by linarith : 1 ≤ 200 * T)) h
  have et : e t = exp d * e s := by unfold e d; rw [← Real.exp_add]; congr 1; ring
  rw [ng, sub_sub_cancel, dist_eq_norm]
  unfold g
  rw [← sub_smul, sub_sub_sub_cancel_left, et, ← sub_one_mul, norm_smul, un, mul_one,
    norm_mul, Real.norm_of_nonneg (show 0 ≤ e s from Real.exp_nonneg _), ← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h1) (by linarith))
    (by linarith)

namespace Plan

variable (P : Plan A R X h B T) {x y : U A} (m : Model (domain A R T) R h x)

include P

/-! ## Radial projection length -/

private lemma motion {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) {a} (ha : a ∈ A) :
    dist (m.f z) (m.f w) ≤ dist (m.f z) a / 2 := by
  rw [← dist_sub_right _ _ a, dist_eq_norm (m.f z) a]
  exact motion_bound (m.cov.diff.sub_const a) P.T1
    (fun _ hu => by simpa only [dist_eq_norm] using P.domain_dist (m.cov.maps hu) ha) hz hw near

private lemma length (i : Fiber m.f y) :
    ∃ n, Short (testRadius R X) n (m.path i) ∧
      (n : ℝ) + 2 ≤ B * T * (1 + depth i.z) := by
  have tp := P.Tp
  have dn := depth_nonneg i.mem
  let s := T * (1 + depth i.z)
  have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le P.T1 (by linarith)
  let n := ⌈200 * s⌉₊
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  obtain ⟨g,g0,g1,gc,gd,near⟩ := radial P.T1 i.mem
  refine ⟨n,m.short_of_lift i g0 g1 gc gd (Nat.cast_pos.mp np) ?_, ?_⟩
  · intro u v huv a b ha hb
    have h : 200 * T * (depth i.z * dist u v) ≤ 1 := by
      rw [← mul_assoc]
      calc
        _ ≤ (n : ℝ) * (1 / n) := by
          gcongr
          exact le_trans (by unfold s; linarith) (Nat.le_ceil _)
        _ = _ := by field_simp
    refine ⟨P.test_in (ha ▸ m.cov.maps (gd u)), P.test_in (hb ▸ m.cov.maps (gd v)), ?_, ?_⟩
    · rw [Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd u) (gd v) (near u v h)
    · rw [dist_comm a, Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd v) (gd u) (near v u (by rwa [dist_comm]))
  · have h : (n:ℝ) < 200 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_assoc]
    change _ ≤ B * s
    linarith [mul_le_mul_of_nonneg_right P.B_large (zero_le_one.trans s1)]

private lemma short [CarrierClaim] (i : Fiber m.f y) (hy : InCore R y)
    (hi : depth i.z ≤ 40 * T) :
    Short R ⌈overhead R * X ^ 2⌉₊ (m.path i) := by
  have bp := P.Bp
  have tp := P.Tp
  have cut : 1 + depth i.z ≤ B * T := by
    linarith [P.T1, mul_le_mul_of_nonneg_right P.B_large tp.le]
  have ceil : (⌈R ^ 30⌉₊ : ℝ) ≤ B ^ 6 := by
    rw [show R ^ 30 = B ^ 5 by rw [P.Bdef, ← pow_mul]]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ' B 5]
    linarith [mul_le_mul_of_nonneg_right P.B_large (pow_nonneg bp.le 5),
      one_le_pow₀ (n := 5) P.B1]
  obtain ⟨n,hs,hn⟩ := P.length m i
  refine (hs.shrink P.geo m.core_x hy).mono_length
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ B * T * (B * T) * B^6 := by
      gcongr
      exact hn.trans (by gcongr)
    _ = B ^ 14 * X ^ 2 := by rw [P.Tdef]; ring
    _ ≤ _ := by gcongr; exact P.budget _ (by decide)

/-! ## Localization against a test -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ∀ y, πpath x y → E} {N : U A → Seminorm ℂ E}
    (test : Test R X h N q)

include test

private lemma cost (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 4 + 2 * X * h) := by
  obtain ⟨n,hs,hn⟩ := P.length m i
  have b : 4 * (B * T) ≤ overhead R * X := calc
    _ ≤ B * (B * T) := by
      have := P.Bp; have := P.Tp
      gcongr; linarith [P.B_large]
    _ = B ^ 5 * X := by rw [P.Tdef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.budget _ (by decide)) P.Xp.le
  have d1 : 0 ≤ 1 + depth i.z := by have := depth_nonneg i.mem; positivity
  have le : (n : ℝ) ≤ (1 + depth i.z) / 4 * (overhead R * X) := by
    linarith [mul_le_mul_of_nonneg_right b d1]
  have fee : (n : ℝ) * h / (overhead R * X) ≤ (1 + depth i.z) / 4 * h := by
    rw [div_le_iff₀ (mul_pos (overhead_pos P.geo.pos) P.Xp), mul_right_comm _ (h : ℝ)]
    gcongr
  refine (test.growth hs).trans (Real.exp_le_exp.mpr ?_)
  linarith [le_mul_of_one_le_left P.hp.le P.X1]

private lemma cost' (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (2 * X * h) := by
  rw [← Real.exp_add]
  exact (P.cost m test i).trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg (depth_nonneg i.mem) P.hp.le]))

variable [FiniteDimensional ℂ E]

private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, m.Growth (q y) C := by
  obtain ⟨D,hD,u⟩ := test.extn.uniform (isCompact_core A (testRadius_pos ..))
  refine ⟨D * exp (2 * X * h), by positivity, fun y i => ?_⟩
  rw [mul_left_comm _ D]
  exact (u y (P.test_in (i.over ▸ m.cov.maps i.mem)) _).trans
    (mul_le_mul_of_nonneg_left (P.cost' m test i) hD.le)

private lemma push_diff :
    DifferentiableOn ℂ (m.push q) (domain A R T) := by
  obtain ⟨C,hC,u⟩ := P.growth m test
  exact fun _ hz =>
    (m.push_diff hz univ_mem (fun _ _ => test.analytic) hC
      (.of_forall fun _ _ => u _)).differentiableWithinAt

private lemma push_bound (y : U A) :
    N y (m.push q y) ≤ m.total y * exp (2 * X * h) := by
  rw [m.push_at]
  exact m.seminorm_fiberSum (N y) (by positivity) (P.cost' m test)

private lemma tail (hy : InCore R y) :
    N y (m.push q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-3 * T * h) := by
  obtain ⟨C,-,u⟩ := P.growth m test
  have sum := m.summable_term (u y)
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  have tb : B ≤ T := by linarith [P.T_lin, P.Bp]
  have small (i) (hi : i ∉ m.cut y (40*T)) :
      N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (-4 * T * h) := by
    have dep := le_of_not_ge (mt (m.mem_cut).mpr hi)
    rw [← Real.exp_add]
    exact (P.cost m test i).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right dep P.hp.le,
        mul_le_mul_of_nonneg_right tx P.hp.le, mul_nonneg P.Tp.le P.hp.le]))
  rw [m.push_at]
  refine (m.tail sum (N y) (by positivity) _ small).trans ?_
  refine (mul_le_mul_of_nonneg_right (P.core_total m hy) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tb P.hp.le]

private lemma localize :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (Q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-X * h) := by
  obtain ⟨Q,hQ,hQx,herr⟩ := P.polynomialize m test.extn
    (P.push_diff m test) (P.push_bound m test)
  refine ⟨Q,hQ,hQx.trans (m.push_diag q), fun y hy => ?_⟩
  rw [← sub_add_sub_cancel (Q y) (m.push q y)]
  refine (map_add_le_add ..).trans ?_
  rw [← neg_sub (m.push q y) (Q y), map_neg_eq_map]
  refine (add_le_add (herr y hy) (P.tail m test hy)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  linarith [mul_le_mul_of_nonneg_right tx P.hp.le, one_le_mul_of_one_le_of_one_le P.T1 P.h1]

end

end Plan

/-! ## Group the weights -/

variable {x y : U A} (m : Model (domain A R T) R h x)

private def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)

private lemma group_norm (s : Finset (Fiber m.f y)) (u : Finset (πpath x y)) :
    ∑ p ∈ u, ‖groupWeights m s p‖ ≤ ∑ i ∈ s, ‖m.weight i.z‖ := by
  classical
  unfold groupWeights
  simp only [Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Finsupp.single_apply, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq]
  split <;> simp

private def raw (y : U A) := groupWeights m (m.cut y (40*T))

private lemma raw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : πpath x y → E) :
    ∑ p ∈ (raw m y).support, raw m y p • q p =
      ∑ i ∈ m.cut y (40*T), m.term q i := by
  change Finsupp.linearCombination ℂ q (raw m y) = _
  rw [raw, groupWeights, map_sum]
  simp [Model.term]

namespace Plan

variable (P : Plan A R X h B T)

include P

private lemma raw_short [CarrierClaim] (hy : InCore R y)
    {p} (hp : p ∈ (raw m y).support) :
    Short R ⌈overhead R * X ^ 2⌉₊ p := by
  classical
  rw [Finsupp.mem_support_iff, raw, groupWeights, Finsupp.finsetSum_apply] at hp
  obtain ⟨i,hi,hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hpi
  split at hpi
  · subst p
    exact P.short m i hy (m.mem_cut.mp hi)
  · exact absurd rfl hpi

private lemma raw_mass (hy : InCore R y) (s : Finset (πpath x y)) :
    ∑ p ∈ s, ‖raw m y p‖ ≤ exp (overhead R * h) := by
  refine (group_norm m _ _).trans ((Finset.sum_le_sum
    (fun i _ => m.norm_weight_le i.mem)).trans ((m.sum_mass_le_total _).trans
    ((P.core_total m hy).trans ?_)))
  gcongr; linarith [P.budget_lin, P.B1]

private lemma raw_diag : raw m x = Finsupp.single (.refl x) 1 := by
  rw [raw, groupWeights,
    Finset.sum_eq_single_of_mem m.origin (m.mem_cut.mpr (by simp [Model.origin, P.Tp.le]))]
  · rw [m.path_origin]
    simp [Model.origin, m.weight_zero]
  · intro i _ hi
    rw [m.weight_diag (fun e => hi (Fiber.ext e)) i.over]
    simp

private lemma tiny : (1 / 10 : ℝ)^h * 2 ≤ exp (-(h : ℝ)) := by
  have small : (2:ℝ) * (1 / 10) ≤ exp (-1) := by
    have h := Real.add_one_le_exp (-1/2)
    rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (Real.exp_nonneg _))
  rw [show -(h : ℝ) = h * (-1 : ℝ) by ring, Real.exp_nat_mul, mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) small h)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by have := P.four; omega)

private lemma raw_near (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    exp (-overhead R * h) ≤ ‖raw m y (direct x y)‖ ∧
      ∀ u : Finset (πpath x y), direct x y ∉ u →
        ∑ p ∈ u, ‖raw m y p‖ ≤ exp (-(h : ℝ)) * ‖raw m y (direct x y)‖ := by
  classical
  obtain ⟨yball,s,i,hs,sx,sy,di,lo,off⟩ := m.dominant hy hxy
  have dir : m.path i = direct x y := by
    have := P.geo.pos
    have eq := m.path_trans (convex_ball ..) (m.region.margin m.core_x)
      (mem_ball_self (by positivity)) yball hs (i := m.origin) sx sy
    rwa [m.path_origin, Path.Homotopic.Quotient.refl_trans, eq_comm] at eq
  let a := m.weight i.z
  let S := (m.cut y (40*T)).erase i
  let w := groupWeights m S
  have eq : raw m y = Finsupp.single (direct x y) a + w := by
    have mem := m.mem_cut.mpr (di.trans (by linarith [P.T1] : (1:ℝ) ≤ 40*T))
    rw [raw, groupWeights, ← Finset.add_sum_erase _ _ mem, dir]
    rfl
  have cost (u : Finset (πpath x y)) :
      ∑ p ∈ u, ‖w p‖ ≤ (1 / 10 : ℝ)^h * ‖a‖ :=
    (group_norm m S u).trans (off S (Finset.notMem_erase _ _))
  have hdir : ‖a‖ ≤ 2 * ‖raw m y (direct x y)‖ := by
    have at_dir := cost {direct x y}
    rw [Finset.sum_singleton] at at_dir
    have small : (1 / 10 : ℝ)^h * 2 ≤ 1 :=
      P.tiny.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.hp.le))
    have n := norm_sub_le (raw m y (direct x y)) (w (direct x y))
    have val : raw m y (direct x y) - w (direct x y) = a := by simp [eq]
    rw [val] at n
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg a)]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ ‖a‖ * (R ^ (110 * (A.card + 2))) ^ h := lo
      _ ≤ (2 * ‖raw m y (direct x y)‖) * exp (B*h) :=
        mul_le_mul_of_nonneg hdir P.core_cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        gcongr
        have : 2 ≤ exp (B*h) := by
          linarith [Real.add_one_le_exp (B*h), one_le_mul_of_one_le_of_one_le P.B1 P.h1]
        refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le]
  · intro u hu
    calc
      _ = ∑ p ∈ u, ‖w p‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ne : direct x y ≠ p := by rintro rfl; exact hu hp
        simp [eq, ne]
      _ ≤ (1 / 10 : ℝ)^h * (2 * ‖raw m y (direct x y)‖) :=
        (cost u).trans (mul_le_mul_of_nonneg_left hdir (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right P.tiny (norm_nonneg _)

/-! ## Assemble the packet -/

private theorem packet [CarrierClaim] : Nonempty (Packet A R X h) := by
  classical
  let m (x : U A) (hx : InCore R x) :=
    Classical.choice (exists_model P.region P.four hx)
  let w (x y : U A) :=
    if h : InCore R x ∧ InCore R y then raw (m x h.1) y else 0
  have val (x y : U A) (hx : InCore R x) (hy : InCore R y) :
      w x y = raw (m x hx) y := dite_eq_left ⟨hx,hy⟩
  exact ⟨{
    w := w
    short := by
      intro x y p hp
      unfold w at hp
      split at hp
      · rename_i hxy
        exact P.raw_short (m x hxy.1) hxy.2 hp
      · simp at hp
    diag := fun {x} hx => (val x x hx hx).trans (P.raw_diag (m x hx))
    mass := by
      intro x y
      unfold w
      split
      · rename_i hxy
        exact P.raw_mass (m x hxy.1) hxy.2 _
      · simpa using Real.exp_nonneg (overhead R * h)
    direct_lower := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).1
    off_direct := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).2
    localize := by
      intro E _ _ _ x N q hx test
      obtain ⟨Q,hQ,hQx,error⟩ := P.localize (m x hx) test
      refine ⟨Q,hQ,hQx,fun y hy => ?_⟩
      rw [val x y hx hy, raw_eval]
      exact error y hy
  }⟩

end Plan

end Trim

public theorem KernelClaim.assemblyStep [CarrierClaim] : KernelClaim := by
  constructor
  intro A R X h hg hX hh
  exact Trim.Plan.packet ⟨hg,hX,hh,rfl,rfl⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel
