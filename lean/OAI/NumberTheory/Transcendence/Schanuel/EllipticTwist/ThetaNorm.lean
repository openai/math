module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Lattice
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta

/-! # Theta norm estimates and local matrix factorization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open MixedTate.Elliptic
open scoped Matrix

variable {τ : ℍ} {z : ℂ}

lemma away_lat : Away τ z ↔ z ∉ MixedTate.Elliptic.lat τ := by
  rw [mem_lat]
  constructor
  · rintro h ⟨a,b,e⟩
    apply h ![a,b]
    simp [← e, lat, arg, inc]
  · intro h n e
    exact h ⟨n 0, n 1, by simp [e, lat, arg, inc]⟩

lemma Away.ok (h : Away τ z) : z ∉ MixedTate.Elliptic.lat τ := away_lat.mp h
lemma Away.neg (h : Away τ z) : Away τ (-z) := away_lat.mpr (off_neg h.ok)
lemma Away.nz (h : Away τ z) : theta τ z ≠ 0 := theta_ne h.ok

lemma norm_ex (z : ℂ) : ‖ex z‖ = Real.exp (- (2 * Real.pi * z.im)) := by
  simp [ex, Complex.norm_exp, tatePeriod]

def weight (τ : ℍ) (z : ℂ) : ℝ := Real.pi * z.im ^ 2 / τ.im

def U (τ : ℍ) (z : ℂ) : ℝ := Real.exp (-weight τ z) * ‖theta τ z‖

lemma U_nonneg (τ : ℍ) (z : ℂ) : 0 ≤ U τ z :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma U_pos (h : Away τ z) : 0 < U τ z :=
  mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h.nz)

namespace U

lemma neg (τ : ℍ) (z) : U τ (-z) = U τ z := by
  simp [U, weight, theta_neg]

lemma one (τ : ℍ) : Function.Periodic (U τ) 1 := by
  intro z
  simp [U, weight, theta_one]

lemma tau (τ : ℍ) : Function.Periodic (U τ) τ := by
  intro z
  simp [U, weight, theta_tau, norm_ex, ← mul_assoc, ← Real.exp_add]
  left
  field_simp [τ.im_ne_zero]
  ring

open Set

private lemma slope_ne (z : ℂ) (hz : |z.re| ≤ 1 / 2) : dslope ex 0 z ≠ 0 := by
  obtain rfl | h := eq_or_ne z 0
  · rw [dslope_same, (ex_deriv _).deriv]
    simp
  rw [dslope_of_ne _ h, slope_def_field]
  simp [h, sub_eq_zero, ex_eq_one]
  rintro n rfl
  simp at h hz
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
  linarith

private lemma ex_small (z : ℂ) (h : 1 / 4 ≤ z.im) : ‖ex z‖ ≤ 1 / 2 := by
  rw [norm_ex, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Real.add_one_le_exp (2 * Real.pi * z.im), Real.two_le_pi]

private lemma first_factor :
    ∃ B, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ 1 / 2 → 0 ≤ z.im → z ≠ 0 →
      Real.log ‖1 - ex z‖ ≤ B ∧
      min 0 (Real.log ‖z‖) - B ≤ Real.log ‖1 - ex z‖ := by
  have cp : IsCompact ((Icc (-(1/2)) (1/2)) ×ℂ (Icc 0 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn (f := fun z => Real.log ‖dslope ex 0 z‖)
    (by
      intro z hz
      have : ContinuousAt (dslope ex 0) z := by
        obtain rfl|h := eq_or_ne z 0
        · exact continuousAt_dslope_same.mpr (ex_ana _).differentiableAt
        · exact (continuousAt_dslope_of_ne h).mpr (ex_ana _).continuousAt
      exact (this.norm.log (norm_ne_zero_iff.mpr (slope_ne z (abs_le.mpr hz.1)))).continuousWithinAt)
  refine ⟨|C|+2, by positivity, ?_⟩
  intro z re im z0
  have fac : ‖1 - ex z‖ = ‖z‖ * ‖dslope ex 0 z‖ := by
    simpa [norm_sub_rev] using (congrArg norm (sub_smul_dslope ex 0 z)).symm

  have dp := norm_pos_iff.mpr (slope_ne z re)
  have zp := norm_pos_iff.mpr z0
  constructor
  · apply (Real.log_le_sub_one_of_pos (fac.symm ▸ mul_pos zp dp)).trans
    have : ‖ex z‖ ≤ 1 := by rw [norm_ex]; simp; positivity
    linarith [norm_sub_le (1 : ℂ) (ex z), norm_one (α := ℂ), abs_nonneg C]
  obtain h|h := le_total z.im 1
  · rw [fac, Real.log_mul zp.ne' dp.ne']
    specialize b z ⟨abs_le.mp re, im, h⟩
    rw [Real.norm_eq_abs, abs_le] at b
    linarith [min_le_right (0 : ℝ) (Real.log ‖z‖), le_abs_self C]
  · apply le_trans _ (Real.log_le_log (show 0 < 1 / 2 by norm_num) ?_)
    · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      linarith [min_le_left (0 : ℝ) (Real.log ‖z‖), abs_nonneg C,
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    · linarith [norm_sub_norm_le (1 : ℂ) (ex z), ex_small z (by linarith),
        norm_one (α := ℂ)]

open Metric Poch

private lemma tail :
    ∃ B, 0 ≤ B ∧ ∀ q a : ℂ, ‖q‖ ≤ 1 / 2 → ‖a‖ ≤ 1 / 2 → |Real.log ‖P q a‖| ≤ B := by
  have cp := isCompact_closedBall (0 : ℂ) (1 / 2)
  obtain ⟨B,b⟩ := (cp.prod cp).exists_bound_of_continuousOn
    (f := fun p => Real.log ‖P p.1 p.2‖) (by
      rintro ⟨q,a⟩ ⟨hq,ha⟩
      simp at hq ha
      have v : ‖q‖ < 1 := by linarith
      exact ((P_joint v a).ana.continuousAt.norm.log
        (norm_ne_zero_iff.mpr (unit_ne v (by linarith)))).continuousWithinAt)
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro q a hq ha
  exact (b (q,a) ⟨by simpa using hq, by simpa using ha⟩).trans (le_abs_self _)

private lemma total (h : Away τ z) :
    Real.log (U τ z) = -weight τ z + Real.pi * z.im +
      Real.log ‖1 - ex z‖ + Real.log ‖P (ex τ) (ex (z + τ))‖ +
      Real.log ‖P (ex τ) (ex (τ-z))‖ - Real.log ‖tatePeriod‖ -
      2 * Real.log ‖P (ex τ) (ex τ)‖ := by
  rw [U, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h.nz), Real.log_exp]
  have v := h.nz
  rw [theta, P_rec (ex_lt τ), ← ex_add] at v ⊢
  simp at v

  simp only [norm_div, norm_mul, norm_neg, norm_pow]
  rw [Real.log_div, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_pow,
    norm_ex, Real.log_exp]
  · simp; ring
  all_goals simp [v]

private lemma strip_est :
    ∃ C, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∀ z : ℂ, |z.re| ≤ 1 / 2 → 0 ≤ z.im → z.im ≤ τ.im / 2 → Away τ z →
      Real.log (U τ z) ≤ C * τ.im ∧
      min 0 (Real.log ‖z‖) - C * τ.im ≤ Real.log (U τ z) := by
  obtain ⟨B,B0,F⟩ := first_factor
  obtain ⟨A,A0,T⟩ := tail
  refine ⟨Real.pi + (B + 4*A + |Real.log ‖tatePeriod‖|)*2, by positivity, ?_⟩
  intro τ Y z re lo hi h
  have q := ex_small τ (by simpa using show 1 / 4 ≤ τ.im by linarith)
  have a := abs_le.mp (T _ _ q q)
  have b := abs_le.mp (T _ _ q (ex_small (z+τ) (by simp; linarith)))
  have c := abs_le.mp (T _ _ q (ex_small (τ-z) (by simp; linarith)))
  specialize F z re lo (by simpa using h 0)
  have d : 0 ≤ weight τ z := div_nonneg (by positivity) τ.im_pos.le
  have e : weight τ z ≤ Real.pi * z.im := by
    apply (div_le_iff₀ τ.im_pos).mpr
    rw [mul_assoc, sq]
    gcongr
    linarith

  have f := abs_le.mp (le_refl |Real.log ‖tatePeriod‖|)
  have g := mul_le_mul_of_nonneg_left Y (show 0 ≤ B + 4*A + |Real.log ‖tatePeriod‖| by positivity)
  have i := mul_le_mul_of_nonneg_left (show z.im ≤ τ.im by linarith) Real.pi_pos.le
  rw [total h]
  constructor <;> linarith

private lemma reduce (τ : ℍ) (z : ℂ) :
    ∃ n, |(z - lat τ n).re| ≤ 1 / 2 ∧ |(z - lat τ n).im| ≤ τ.im / 2 := by
  let m := round (z.im / τ.im)
  let n := round (z.re - m * τ.re)
  refine ⟨![m,n], ?_⟩
  simp [lat,arg,inc,← sub_sub]
  constructor
  · simpa using abs_sub_round (z.re - m * τ.re)
  · have h : |z.im / τ.im - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [div_sub' τ.im_ne_zero, mul_comm τ.im, abs_div, abs_of_pos τ.im_pos, div_le_iff₀ τ.im_pos] at h
    linarith

lemma periodic (τ : ℍ) (n) : Function.Periodic (U τ) (lat τ n) := by
  simpa [lat,arg,inc] using ((tau τ).zsmul (n 0)).add_period (((one τ).zsmul (n 1)))

structure Estimate where
  C : ℝ
  pos : 0 < C
  upper (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (z : ℂ) : U τ z ≤ Real.exp (C * τ.im)
  lower (τ : ℍ) (Y : 1 / 2 ≤ τ.im) (z : ℂ) (h : ℝ) :
    0 ≤ h → Guard τ h z → Real.exp (-h - C * τ.im) ≤ U τ z

private lemma global_est :
    ∃ C, 0 < C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
    ∀ z : ℂ, Away τ z →
      ∃ n, Real.log (U τ z) ≤ C * τ.im ∧
        min 0 (Real.log ‖z - lat τ n‖) - C * τ.im ≤ Real.log (U τ z) := by
  obtain ⟨C,hC,e⟩ := strip_est
  refine ⟨C,hC,?_⟩
  intro τ Y z hz
  obtain ⟨n,a,b⟩ := reduce τ z
  refine ⟨n, ?_⟩
  rw [← (periodic τ n).sub_eq z]
  have h : Away τ (z - lat τ n) := fun m f => hz (m+n) (by rw [lat_add, ← f]; ring)
  obtain s|s := le_total 0 (z - lat τ n).im
  · exact e τ Y _ a s (abs_le.mp b).2 h
  · specialize e τ Y (-(z - lat τ n)) (by rwa [Complex.neg_re, abs_neg])
      (by rwa [Complex.neg_im, neg_nonneg]) (by rw [Complex.neg_im]; linarith [(abs_le.mp b).1])
      h.neg
    rwa [neg, norm_neg] at e

theorem estimate : Nonempty Estimate := by
  obtain ⟨C,hC,e⟩ := global_est
  refine ⟨⟨C,hC,?_,?_⟩⟩
  · intro τ Y z
    by_cases h : Away τ z
    · obtain ⟨n,a,b⟩ := e τ Y z h
      exact (Real.log_le_iff_le_exp (U_pos h)).mp a
    · rw [away_lat, not_not, ← theta_zero_iff] at h
      simp [U, h, (Real.exp_pos _).le]
  · intro τ Y z h hh g
    obtain ⟨n,a,b⟩ := e τ Y z g.away
    apply (Real.le_log_iff_exp_le (U_pos g.away)).mp
    apply le_trans _ b
    gcongr
    refine le_min (by linarith) ?_
    simpa [dist_eq_norm] using Real.log_le_log (Real.exp_pos _) (g n)

end U

theorem Potential.of_estimates : Potential := by
  obtain ⟨C,hC,e⟩ := U.global_est
  refine ⟨C,hC, ?_⟩
  intro τ Y
  refine ⟨theta τ, fun z => (joint_theta τ z).slice.differentiableAt, ?_⟩
  intro z δ hd sep
  have hz : Away τ z := fun n => dist_pos.mp (hd.trans_le (sep n))
  refine ⟨hz.nz, ?_⟩
  obtain ⟨n,a,b⟩ := e τ Y z hz
  have l : Real.log ‖theta τ z‖ - weight τ z = Real.log (U τ z) := by
    rw [U, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz.nz), Real.log_exp]; ring

  rw [← l] at a b
  have h := Real.log_le_log hd (sep n)
  rw [dist_eq_norm] at h
  have k : -|Real.log δ| ≤ min 0 (Real.log ‖z - lat τ n‖) :=
    le_min (by simp) ((neg_abs_le _).trans h)
  unfold weight at a b
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log δ)]

/-! ## Peel factory -/

open Matrix
open scoped Matrix.Norms.Elementwise ComplexConjugate

namespace Factory

private lemma null (A : Block) (h : A.det = 0) :
    ∃ x : Fin 2 → ℂ, ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 ∧ A *ᵥ x = 0 := by
  obtain ⟨x,hx,a⟩ := exists_mulVec_eq_zero_iff.mpr h
  have : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun e => hx (by ext i; fin_cases i <;> assumption)
      positivity
    · positivity
  refine ⟨(Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2))⁻¹ • x, ?_, by rw [mulVec_smul, a, smul_zero]⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, sq_abs,
    mul_pow, inv_pow, Real.sq_sqrt this.le]
  rw [← mul_add, inv_mul_cancel₀ this.ne']

private lemma pivot (A : Block) (h : A.det = 0) :
    ∃ V : Block, V ∈ unitary Block ∧ V.det = 1 ∧
      (∀ i j, ‖V i j‖ ≤ 1) ∧ ∀ i, (A * V) i 0 = 0 := by
  obtain ⟨x,hx,a⟩ := null A h
  let V := !![x 0, -conj (x 1); x 1, conj (x 0)]
  have c : x 0 * conj (x 0) + x 1 * conj (x 1) = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast hx
  have v : star V * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, mul_apply, star_apply, Fin.sum_univ_two]
    · linear_combination c
    · ring
    · ring
    · linear_combination c
  refine ⟨V, ⟨v,mul_eq_one_comm.mp v⟩, ?_, ?_, ?_⟩
  · simp [V,det_fin_two]; linear_combination c
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V] <;>
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · intro i
    simpa [mul_apply, V, Fin.sum_univ_two, mulVec, dotProduct] using congrFun a i

structure Seed (n : ℕ) (M : ℝ) (f : ℂ → Block) : Prop where
  pos : 0 ≤ M
  hol (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) (i j : Fin 2) : AnalyticAt ℂ (fun w => f w i j) z
  det_punct (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) (hz0 : z ≠ 0) : (f z).det = z ^ n
  bd (z : ℂ) (hz : ‖z‖ = 1 / 4) (i j : Fin 2) : ‖f z i j‖ ≤ M

namespace Seed
variable {n : ℕ} {M : ℝ} {f : ℂ → Block}

lemma det (hf : Seed n M f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : (f z).det = z ^ n := by
  obtain h|h := ne_or_eq z 0
  · exact hf.det_punct z hz h
  subst z
  have c : ContinuousAt (fun z => (f z).det) 0 := by
    simp only [det_fin_two]
    exact (((hf.hol _ hz ..).mul (hf.hol _ hz ..)).sub
      ((hf.hol _ hz ..).mul (hf.hol _ hz ..))).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ)) c.continuousWithinAt
    ((continuousAt_id.pow n).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds 0 (by norm_num : (0:ℝ) < 1/4))] with z h g
  exact hf.det_punct z (by simpa using g) h

open Metric in
lemma bound (hf : Seed n M f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : ‖f z‖ ≤ M := by
  refine (Matrix.norm_le_iff hf.pos).mpr fun i j => ?_
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) (1/4)) (f := fun z => f z i j) isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (hf.hol w (by simpa [closure_closedBall] using hw) i j).differentiableAt.differentiableWithinAt
  · rw [frontier_closedBall _ (by norm_num)]
    exact fun w hw => hf.bd w (by simpa using hw) i j
  · exact subset_closure (by simpa using hz)

private lemma anads {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (dslope f 0) z := by
  obtain rfl|e := eq_or_ne z 0
  · exact ana_dslope h
  apply ((h.sub (analyticAt_const (v := f 0))).div analyticAt_id e).congr
  filter_upwards [eventually_ne_nhds e] with w hw
  simp [dslope_of_ne _ hw, slope_def_field]

lemma step (hf : Seed (n+1) M f) :
    ∃ u : Block, ∃ g : ℂ → Block, u ∈ unitary Block ∧ u.det = 1 ∧
      (∀ z, f z = g z * layer z * u) ∧ Seed n (8*M) g := by
  obtain ⟨V,u,d,b,h⟩ := pivot (f 0) (by rw [hf.det 0 (by norm_num)]; simp)
  let g (z : ℂ) : Block := Matrix.of fun i j =>
    if j = 0 then dslope (fun w => (f w * V) i 0) 0 z else (f z * V) i j
  have zero (z) (i) : g z i 0 * z = (f z * V) i 0 := by
    rw [mul_comm]
    simpa [g,h] using sub_smul_dslope (fun w => (f w * V) i 0) 0 z
  have e (z) : g z * layer z = f z * V := by
    ext i j
    rw [mul_apply]
    fin_cases j <;> simp [layer, Fin.sum_univ_two, zero]
    simp [g]
  refine ⟨star V,g,⟨by simpa using u.2, by simpa using u.1⟩, ?_, ?_, ?_⟩
  · change Vᴴ.det = _
    simp [d]
  · intro z
    rw [e,mul_assoc,u.2,mul_one]
  refine ⟨mul_nonneg (by norm_num) hf.pos, ?_, ?_, ?_⟩
  · intro z hz i j
    have a (j) : AnalyticAt ℂ (fun w => (f w * V) i j) z := by
      simp only [mul_apply,Fin.sum_univ_two]
      exact ((hf.hol z hz ..).mul analyticAt_const).add ((hf.hol z hz ..).mul analyticAt_const)
    by_cases hj : j = 0
    · simpa [g,hj] using anads (a 0)
    · simpa [g,hj] using a j
  · intro z hz zn
    apply mul_right_cancel₀ zn
    have de := congrArg Matrix.det (e z)
    rw [det_mul,det_mul,d,hf.det _ hz,show (layer z).det = z by simp [layer,det_fin_two],
      pow_succ, mul_one] at de
    exact de
  · intro z hz i j
    have a : ‖(f z * V) i j‖ ≤ 2 * M := by
      have c (k) : ‖f z i k * V k j‖ ≤ M := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (b k j)).trans (hf.bd _ hz i k)
      rw [mul_apply, Fin.sum_univ_two, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (c _) (c _))
    obtain rfl|hj := eq_or_ne j 0
    · rw [← zero, norm_mul,hz] at a
      linarith
    · simpa [g,hj] using a.trans (show _ ≤ 8*M by linarith [hf.pos])

theorem make {F : ℂ → Block} (hf : Seed 4 M f)
    (eqn : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → z ^ 2 • F z = f z)
    {B} (b : 4096 * M ≤ B) :
    Nonempty (Peel F B) := by
  obtain ⟨u₃,_,h₃,d₃,e₃,s⟩ := (step (n := 3) hf)
  obtain ⟨u₂,_,h₂,d₂,e₂,s⟩ := (step (n := 2) s)
  obtain ⟨u₁,_,h₁,d₁,e₁,s⟩ := (step (n := 1) s)
  obtain ⟨u₀,g,h₀,d₀,e₀,s⟩ := (step (n := 0) s)
  refine ⟨⟨g, ![u₀,u₁,u₂,u₃], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · exact fun z hz i j => (s.hol z hz i j).differentiableAt
  · intro z hz
    rw [s.det z hz,pow_zero]
  · intro z hz
    exact (s.bound z hz).trans (by linarith)
  · intro z zn hz
    rw [eqn z zn hz,e₃,e₂,e₁,e₀]
    rfl

end Seed
end Factory

variable {p : Row} {h : ℝ}

lemma Off.w (hp : Off p) (τ : ℍ) : Away τ (arg τ p) := (away_iff _ _).mpr hp

lemma Off.neg (hp : Off p) : Off (-p) := fun n e => hp (-n) (by rw [inc_neg, ← e, neg_neg])

lemma Valid.neg (hp : Valid p) : Valid (-p) := by simpa [Valid] using Off.neg hp

lemma Valid.two (hp : Valid p) (τ : ℍ) : Away τ (arg τ (p + p)) := Off.w hp τ

lemma Away.plus (hz : Away τ z) (n) : Away τ (z + lat τ n) := fun m e =>
  hz (m + -n) (by rw [lat_add,lat_neg, ← e]; ring)

lemma Guard.neg (hz : Guard τ h z) : Guard τ h (-z) := by
  intro n
  simpa [lat_neg] using (show _ ≤ dist (-z) (-lat τ (-n)) by simpa using hz (-n))

lemma Guard.mono (hz : Guard τ h z) {k} (hk : h ≤ k) : Guard τ k z := fun n =>
  (Real.exp_le_exp.mpr (neg_le_neg hk)).trans (hz n)

lemma exp_half (h) : 2 * Real.exp (-(h+1)) ≤ Real.exp (-h) := by
  have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp (-(h+1)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma Guard.half (hp : Guard τ h (arg τ (p+p))) : Guard τ (h+1) (arg τ p) := by
  intro n
  have t := hp (n+n)
  rw [arg_add, lat_add] at t
  linarith [exp_half h, dist_add_add_le (arg τ p) (arg τ p) (lat τ n) (lat τ n)]

lemma Guard.near (hz : Guard τ h z) {w : ℂ} (hw : dist w z ≤ Real.exp (-(h+1))) :
    Guard τ (h+1) w := by
  intro n
  linarith [exp_half h, hz n, dist_triangle z w (lat τ n), dist_comm w z]

lemma tiny (Y : 1/2 ≤ τ.im) (hz : ‖z‖ ≤ 1/4) (n) : ‖z‖ ≤ dist z (lat τ n) := by
  obtain rfl|hne := eq_or_ne n 0
  · simp
  rw [dist_comm, dist_eq_norm]
  linarith [norm_sub_norm_le (lat τ n) z, norm_lat Y hne]

lemma tinyAway (Y : 1/2 ≤ τ.im) (hz : ‖z‖ ≤ 1/4) (hne : z ≠ 0) : Away τ z := fun n =>
  dist_pos.mp ((norm_pos_iff.mpr hne).trans_le (tiny Y hz n))

lemma sphereGuard (Y : 1/2 ≤ τ.im) (hz : ‖z‖ = 1/4) : Guard τ 2 z := by
  intro n
  apply le_trans _ (tiny Y hz.le n)
  have a := exp_half 1
  have b := exp_half 0
  norm_num at a b
  linarith
