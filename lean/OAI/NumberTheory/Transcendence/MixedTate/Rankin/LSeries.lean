module

import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Formula
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! # Newform L series

Absolute convergence (even for Re s > 3/2, by an elementary
second moment estimate), nonvanishing (prime sieving using the
Hecke relation), and the functional equation (from the Fricke action).

The `horizontal` coefficient match will be reused for the regulator.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular MeasureTheory Set Function.Periodic Filter Topology
open scoped Real

/-- The horizontal line at height `y`. -/
def hz {y : ℝ} (hy : 0 < y) (x : ℝ) : ℍ := ⟨⟨x,y⟩,hy⟩

section

variable {y : ℝ} (hy : 0 < y)

lemma hz_coe (x : ℝ) : (hz hy x : ℂ) = x + y * Complex.I := Complex.ext (by simp [hz]) (by simp [hz])

lemma hz_cont : Continuous (hz hy) := by
  rw [isOpenEmbedding_coe.isInducing.continuous_iff]
  simp_rw [Function.comp_def, hz_coe]
  fun_prop

lemma hz_q_norm (x : ℝ) : ‖qParam 1 (hz hy x)‖ = Real.exp (-2*π*y) := by
  rw [norm_qParam, div_one]
  rfl

lemma hz_q_normSq (x : ℝ) (n : ℕ) :
    Complex.normSq (qParam 1 (hz hy x)^n) = Real.exp (-4*π*n*y) := by
  rw [Complex.normSq_eq_norm_sq, norm_pow, hz_q_norm,
    ← Real.exp_nat_mul, sq, ← Real.exp_add]
  congr 1
  ring

lemma hcusp (f : Newform) : Continuous (f : ℍ → ℂ) :=
  (ModularFormClass.holo f.form).continuous

lemma hcoeff (f : Newform) (n : ℕ) :
    f.a n = ∫ x in Ioc (0:ℝ) 1, 1 / qParam 1 (hz hy x)^n * f (hz hy x) := by
  refine (ModularFormClass.qExpansion_coeff_eq_intervalIntegral f.form
    one_pos (one_period _) n hy).trans ?_
  rw [Complex.ofReal_one, div_one, one_mul, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  congr 1
  · rw [hz_coe]
  · exact congrArg f (UpperHalfPlane.ext (hz_coe hy x).symm)

/-- Pair against any absolutely convergent q expansion on the line. -/
theorem horizontal (f : Newform) (g : ℝ → ℂ)
    {ι : Type*} [Countable ι] (c : ι → ℂ) (n : ι → ℕ)
    (hg : ∀ x, HasSum (fun i => c i * qParam 1 (hz hy x)^n i) (g x)) :
    HasSum (fun i => conj (c i) * f.a (n i) * Real.exp (-4*π*n i*y))
      (∫ x in Ioc (0:ℝ) 1, conj (g x) * f (hz hy x)) := by
  let W i x := conj (c i * qParam 1 (hz hy x)^n i) * f (hz hy x)
  let t i := ‖c i‖ * Real.exp (-2*π*y)^n i
  have hc : Continuous (fun x => f (hz hy x)) := (hcusp f).comp (hz_cont hy)
  have st : Summable t := by
    simpa only [t,norm_mul,norm_pow,hz_q_norm] using (hg 0).summable.norm
  refine (hasSum_integral_of_dominated_convergence (F := W)
    (fun i x => t i * ‖f (hz hy x)‖) ?_ ?_ (.of_forall fun _ => st.mul_right _) ?_
    (.of_forall fun x => ((hg x).map (starRingEnd ℂ) Complex.continuous_conj).mul_right _)).congr_fun ?_
  · intro i
    have hq : Continuous (fun x => qParam 1 (hz hy x)) := by
      simp_rw [qParam, hz_coe]; fun_prop
    unfold W
    apply Continuous.aestronglyMeasurable
    exact ((continuous_const.mul (hq.pow _)).star).mul hc
  · exact fun i => .of_forall fun x => by simp [W,t,hz_q_norm]
  · simp_rw [tsum_mul_right]
    exact (continuous_const.mul hc.norm).integrableOn_Ioc

  · intro i
    rw [hcoeff hy, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [W]
    rw [map_mul, ← hz_q_normSq hy x, Complex.normSq_eq_conj_mul_self]
    have : qParam 1 (hz hy x)^n i ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    field_simp

end

lemma parseval (f : Newform) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => ‖f.a n‖^2 * Real.exp (-4*π*n*y))
      (∫ x in Ioc (0:ℝ) 1, ‖f (hz hy x)‖^2) := by
  have h := horizontal hy f _ f.a (fun n => n) (fun x => f.hasSum _)
  rw [← Complex.hasSum_ofReal]
  simpa only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_mul] using h

lemma second_moment (f : Newform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (∑ k ∈ Finset.Icc 1 n, ‖f.a k‖^2) ≤ (C * n)^2 := by
  let := boundedSpec
  obtain ⟨B,hB⟩ := (BoundedSpec.cusp f.form).bounded
  have b0 : 0 ≤ B := (by positivity : 0 ≤ ‖f I‖ * I.im).trans (hB I)
  refine ⟨B * Real.exp (2*π), by positivity, fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  let y := (n:ℝ)⁻¹
  have hy : 0 < y := inv_pos.mpr hn'
  have integ : IntegrableOn (fun x => ‖f (hz hy x)‖^2) (Ioc (0:ℝ) 1) :=
    (((hcusp f).comp (hz_cont hy)).norm.pow 2).integrableOn_Ioc
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-4*π))]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖f.a k‖^2 * Real.exp (-4*π*k*y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      rw [mul_assoc]
      have hk' : (k : ℝ) * y ≤ 1 := by
        rw [show y = (n:ℝ)⁻¹ from rfl, ← div_eq_mul_inv, div_le_one hn']
        exact_mod_cast (Finset.mem_Icc.mp hk).2
      nlinarith [Real.pi_pos]
    _ ≤ _ := ((parseval f hy).summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (parseval f hy).tsum_eq
    _ ≤ ∫ _x in Ioc (0:ℝ) 1, (B*n)^2 := by
      refine integral_mono integ (integrable_const _) (fun x =>
        pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      rw [← div_inv_eq_mul, le_div_iff₀ hy]
      exact hB _
    _ = _ := by
      simp
      have : Real.exp (2*π)^2 * Real.exp (-(4*π)) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      linear_combination -(B*n)^2 * this

lemma lseries_summable (f : Newform) {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesSummable f.a s := by
  refine LSeriesSummable_of_sum_norm_bigO ?_ (by norm_num : (0:ℝ) ≤ 3/2) hs
  obtain ⟨C,hC,h⟩ := second_moment f
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (by positivity), ← sq_le_sq₀ (by positivity) (by positivity)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n) (fun _ => 1) (fun k => ‖f.a k‖)
  simp at cs
  refine cs.trans ((mul_le_mul_of_nonneg_left (h n hn) (Nat.cast_nonneg _)).trans (le_of_eq ?_))
  rw [mul_pow C (_ ^ (3/2:ℝ)), ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num
  ring

private lemma hecke_prime (f : Newform) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    f.a (p*n) = f.a p * f.a n -
      (if p ∣ n then p * f.eps p * f.a (n / p) else 0) := by
  rw [f.prime_coeff hp, mul_ite, mul_zero, add_sub_cancel_right]

namespace Sieve

def stretch (p : ℕ) (a : ℕ → ℂ) (n : ℕ) := if p ∣ n then a (n/p) else 0

lemma stretch_sum {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ} {s : ℂ}
    (h : HasSum a s) : HasSum (stretch p a) s := by
  have hi : Function.Injective (fun n => p*n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hp
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def, stretch,hp]
  · exact fun n hn => ite_eq_right (fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩)

def cut (s : Finset Nat.Primes) (a : ℕ → ℂ) (n : ℕ) :=
  if ∀ q ∈ s, ¬q.val ∣ n then a n else 0

def recurrence (p : ℕ) (a : ℕ → ℂ) (c d : ℂ) : Prop :=
  ∀ n, a (p*n) = c*a n - d*stretch p a n

lemma cut_rec {s : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∉ s)
    {a : ℕ → ℂ} {c d} (h : recurrence p a c d) : recurrence p (cut s a) c d := by
  have test (n) : (∀ q ∈ s, ¬q.val ∣ p.val * n) ↔ (∀ q ∈ s, ¬q.val ∣ n) := by
    refine forall_congr' fun q => forall_congr' fun hq => not_congr ?_
    rw [q.property.dvd_mul, Nat.prime_dvd_prime_iff_eq q.property p.property,
        or_iff_right (fun e => hp ((show q = p from Subtype.ext e) ▸ hq))]
  intro n
  unfold cut stretch
  simp only [test, h n, stretch]
  by_cases hd : p.val ∣ n
  · have := test (n/p.val)
    rw [Nat.mul_div_cancel' hd] at this
    simp only [← this, ite_eq_left hd]
    split <;> simp
  · rw [ite_eq_right hd, ite_eq_right hd]
    split <;> simp

lemma sum_ne_zero {a : ℕ → ℂ} (ha : a 1 ≠ 0)
    (recurs : ∀ p : Nat.Primes, ∃ c d, recurrence p a c d)
    {v} (hv : HasSum a v) : v ≠ 0 := by
  rintro rfl
  have kills (s) : HasSum (cut s a) 0 := by
    induction s using Finset.induction_on with
    | empty => exact hv.congr_fun fun _ => by simp [cut]
    | @insert p s hp ih =>
      obtain ⟨c,d,h⟩ := recurs p
      let b n := cut s a (p.val * n)
      have hb : HasSum b 0 := by
        rw [show (0:ℂ) = c*0-d*0 by simp]
        exact ((ih.mul_left c).sub ((stretch_sum p.property.pos ih).mul_left d)).congr_fun
          (cut_rec hp h)
      rw [show (0:ℂ) = 0-0 by simp]
      refine (ih.sub (stretch_sum p.property.pos hb)).congr_fun fun n => ?_
      by_cases hd : p.val ∣ n <;> simp [cut,b,stretch,hd,Nat.mul_div_cancel']
  have lim (n) : Tendsto (fun s => cut s a n) atTop (𝓝 (if n=1 then a n else 0)) := by
    apply tendsto_nhds_of_eventually_eq
    split
    next h =>
      subst n
      exact .of_forall fun _ => ite_eq_left (fun q _ => q.property.not_dvd_one)
    next h =>
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      let q : Nat.Primes := ⟨p,hp⟩
      filter_upwards [eventually_ge_atTop ({q} : Finset _)] with s hs
      exact ite_eq_right (fun h => h q (hs (Finset.mem_singleton_self _)) hd)
  have H := tendsto_tsum_of_dominated_convergence hv.summable.norm lim
    (.of_forall fun s n => by unfold cut; split <;> simp)
  simp_rw [fun s => (kills s).tsum_eq] at H
  simp at H
  exact ha H.symm

end Sieve

lemma lseries_term (f : Newform) (s : ℂ) (n : ℕ) :
    LSeries.term f.a s n = f.a n / (n:ℂ)^s := by
  by_cases h : n=0
  · simp [h,f.a_zero]
  · simp [LSeries.term,h]

lemma lseries_ne_zero (f : Newform) {s : ℂ} (hs : 3/2 < s.re) :
    LSeries f.a s ≠ 0 := by
  refine Sieve.sum_ne_zero ?_ ?_ (Summable.hasSum (lseries_summable f hs))
  · simp [f.a_one]
  rintro ⟨p,hp⟩
  refine ⟨LSeries.term f.a s p, p * f.eps p / ((p:ℂ)^s)^2, fun n => ?_⟩
  change LSeries.term _ _ (p*n) = _ - _ * Sieve.stretch p _ _
  rw [Sieve.stretch, lseries_term, lseries_term, lseries_term, hecke_prime f hp,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, lseries_term]
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [ite_eq_right hd,ite_eq_right hd]
    simp [div_eq_mul_inv]
    ring

theorem LValues.assemblyStep : LValues where
  summable f _ hs := lseries_summable f (by linarith)
  ne_zero f n hn := lseries_ne_zero f (by
    rw [Complex.natCast_re]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith)

section FunctionalEquation
open Asymptotics

variable (f : Newform)

private def root := Real.sqrt f.level
private lemma root_pos : 0 < root f := Real.sqrt_pos.mpr (by exact_mod_cast f.positive)

private def point (x : ℝ) : ℍ :=
  ofComplex ((x / root f : ℝ) * Complex.I)

private lemma pt {x} (hx : 0 < x) :
    (point f x : ℂ) = ((x / root f : ℝ) : ℂ) * Complex.I :=
  by
    have hp : 0 < (((x / root f : ℝ) : ℂ) * Complex.I).im := by
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero] using div_pos hx (root_pos f)
    rw [point,ofComplex_apply_of_im_pos hp]

private def ray (x : ℝ) := f (point f x)

private lemma ray_int : LocallyIntegrableOn (ray f) (Ioi 0) := by
  have h : ContinuousOn (point f) (Ioi 0) := by
    rw [isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (show ContinuousOn (fun x : ℝ => ((x / root f : ℝ) : ℂ) * Complex.I)
      (Ioi 0) by fun_prop).congr fun _ hx => pt f hx
  exact ((hcusp f).comp_continuousOn h).locallyIntegrableOn isOpen_Ioi.measurableSet

private lemma ray_top (r : ℝ) : ray f =O[atTop] (fun x : ℝ => x ^ r) := by
  have pi' : (fun x => (point f x).im) =ᶠ[atTop] (fun x => x / root f) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    change Complex.im (point f x) = _
    rw [pt _ hx]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
  have lim : Tendsto (point f) atTop atImInfty :=
    tendsto_comap_iff.mpr ((tendsto_id.atTop_div_const (root_pos f)).congr' pi'.symm)
  obtain ⟨c,hc,h⟩ := CuspFormClass.exp_decay_atImInfty' f.form
  refine (h.comp_tendsto lim).trans
    ((isLittleO_exp_neg_mul_rpow_atTop (div_pos hc (root_pos f)) r).isBigO.congr' ?_
      EventuallyEq.rfl)
  filter_upwards [pi'] with x e
  dsimp only [Function.comp_apply]
  rw [e]
  ring_nf

private lemma mellin_ray (s : ℂ) (hs : 3/2 < s.re) :
    mellin (ray f) s = ((root f / (2*π) : ℝ) : ℂ)^s * Complex.Gamma s * LSeries f.a s := by
  let a := root f / (2*π)
  have hp := root_pos f
  have ha : 0 < a := div_pos hp Real.two_pi_pos
  have hl : HasSum (LSeries.term f.a s) (LSeries f.a s) :=
    Summable.hasSum (lseries_summable f hs)
  have sc : mellin (fun t => ray f (a*t)) s = Complex.Gamma s * LSeries f.a s := by
    refine (hasSum_mellin (p := fun n : ℕ => n) (a := f.a)
      ?_ (by linarith : 0 < s.re) ?_ ?_).unique ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · exact .inl f.a_zero
      · exact .inr (by positivity)
    · intro t ht
      refine (f.hasSum _).congr_fun fun n => ?_
      rw [qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp, pt _ (mul_pos ha ht)]
      congr 2
      dsimp only [a]
      push_cast
      have : (root f : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      rw [Complex.I_sq]
      ring
    · refine hl.summable.norm.congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp [f.a_zero]
      · rw [lseries_term,norm_div,Complex.norm_natCast_cpow_of_pos hn]
    · exact (hl.mul_left _).congr_fun fun n => by rw [lseries_term, Complex.ofReal_natCast, mul_div_assoc]
  rw [mellin_comp_mul_left _ _ ha, Complex.cpow_neg, smul_eq_mul] at sc
  rw [mul_assoc,← sc,mul_inv_cancel_left₀]
  intro hz
  rw [Complex.cpow_eq_zero_iff] at hz
  exact Complex.ofReal_ne_zero.mpr ha.ne' hz.1

variable [GaloisTheory] [FrickeTheory]

private lemma ray_fe (x : ℝ) (hx : 0 < x) :
    ray f (1/x) = (f.w * x^2) * ray f.bar x := by
  have hl : f.bar.level = f.level := GaloisTheory.gal_level _ _
  have hr : root f.bar = root f := by rw [root,hl]; rfl
  have hp := root_pos f
  have nr : (root f : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have sqr : (root f : ℂ)^2 = f.level := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg f.level)
  have e : point f (1/x) = ofComplex (-1 / (f.level * (point f.bar x : ℂ))) := by
    rw [pt _ hx,hr,← sqr]
    unfold point
    congr 1
    push_cast
    field_simp
    rw [Complex.I_sq,neg_div]
  rw [ray,e, FrickeTheory.transform,ray]
  congr 1
  rw [pt _ hx, hr, mul_pow, Complex.I_sq, ← sqr]
  push_cast
  field_simp

private def pair : WeakFEPair ℂ where
  f := ray f
  g := ray f.bar
  k := 2
  ε := f.w
  f₀ := 0
  g₀ := 0
  hf_int := ray_int _
  hg_int := ray_int _
  hk := by norm_num
  hε := FrickeTheory.w_ne_zero f
  h_feq x hx := by simpa using ray_fe f x hx
  hf_top r := by simpa using ray_top f r
  hg_top r := by simpa using ray_top f.bar r

private lemma strong : IsStrongFEPair (pair f) := ⟨rfl,rfl⟩

end FunctionalEquation

theorem LEquation.assemblyStep [GaloisTheory] [FrickeTheory] : LEquation where
  fe := by
    refine ⟨fun f => mellin (ray f), fun f => ?_, fun f s hs => mellin_ray _ _ (by linarith),
      fun f s => ?_⟩
    · change Differentiable ℂ (mellin (pair f).f)
      rw [← (strong f).Λ_eq]
      exact (strong f).differentiable_Λ
    · have h := (pair f).functional_equation ((pair f).k - s)
      rw [sub_sub_cancel, (strong f).Λ_eq, (strong f).symm_Λ_eq] at h
      simpa only [pair, Complex.ofReal_ofNat, smul_eq_mul] using h

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
