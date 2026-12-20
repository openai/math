module

public import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wave

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Complex (ofReal)
open scoped Topology

namespace PoleTest

variable {I : Type} {c z : I → ℂ}

def pulse (z : ℂ) (t : ℝ) := Complex.exp (-t * z)

def sample (c z : I → ℂ) (r : ℝ) (n : ℕ) (i : I) (t : ℝ) :=
  c i * pulse (z i) t * (r / z i)^n

def echo (c z : I → ℂ) (r : ℝ) (n : ℕ) (t : ℝ) :=
  ∑' i, sample c z r n i t

lemma pulse_norm (s : ℂ) (t : ℝ) : ‖pulse s t‖ = exp (-(t*s.re)) := by
  rw [pulse,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]

lemma pulse_decay (s : ℂ) (hs : 0 < s.re) : Tendsto (pulse s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [pulse_norm]
  exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs)

lemma sample_deriv (i : I) (hz : z i ≠ 0) (r : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (sample c z r (n+1) i) (-r * sample c z r n i t) t := by
  have d := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_id' t)).neg.mul_const (z i)).cexp.const_mul (c i)).mul_const
      ((r / z i)^(n+1))
  convert! d using 1
  simp [sample,pulse,pow_succ]

  field_simp

structure Basis (c z : I → ℂ) (r : ℝ) : Prop where
  summable : Summable (fun i => ‖c i‖)
  pos : 0 < r
  stable : ∀ i, 0 < (z i).re
  gap : ∀ i, r ≤ ‖z i‖

namespace Basis

variable {r : ℝ} (h : Basis c z r)
include h

lemma ne (i) : z i ≠ 0 := norm_pos_iff.mp (h.pos.trans_le (h.gap i))

lemma disk (i) : ‖r / z i‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,
    div_le_one (norm_pos_iff.mpr (h.ne i))]
  exact h.gap i

lemma cost (n : ℕ) {t} (ht : 0 < t) (i) :
    ‖sample c z r n i t‖ ≤ ‖c i‖ := by
  rw [sample,norm_mul,norm_mul,norm_pow,pulse_norm]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h.disk i))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by cash [h.stable i])))

lemma series (n : ℕ) {t} (ht : 0 < t) :
    HasSum (fun i => sample c z r n i t) (echo c z r n t) :=
  (h.summable.of_norm_bounded (h.cost n ht)).hasSum

lemma decay (n : ℕ) : Tendsto (echo c z r n) atTop (𝓝 0) := by
  have lim (i) : Tendsto (sample c z r n i) atTop (𝓝 0) := by
    unfold sample
    simpa only [mul_zero,zero_mul] using
      ((pulse_decay (z i) (h.stable i)).const_mul (c i)).mul_const ((r / z i)^n)
  rw [← show ∑' _ : I, (0:ℂ) = 0 from tsum_zero]
  exact tendsto_tsum_of_dominated_convergence h.summable lim
    ((eventually_gt_atTop 0).mono (fun _ ht => h.cost n ht))

lemma derivative (n : ℕ) {t} (ht : 0 < t) :
    HasDerivAt (echo c z r (n+1)) (-r * echo c z r n t) t := by
  rw [(h.series n ht).tsum_eq.symm, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := sample c z r (n+1)) (g' := fun i x => -r * sample c z r n i x)
    (h.summable.mul_left ‖-(r:ℂ)‖) isOpen_Ioi isPreconnected_Ioi
    (fun i x _ => sample_deriv i (h.ne i) r n x) ?_
    ht (h.series _ ht).summable ht
  intro i x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.cost n hx i) (norm_nonneg _)

lemma iterate {T b M : ℝ} (hT : 0 < T) (hb : 0 < b) (α : ℂ)
    (base : ∀ t ≥ T, (α * echo c z r 0 t).re ≤ M * exp (-(t * b))) (n : ℕ) :
    ∀ t ≥ T, (α * echo c z r n t).re ≤ M * exp (-(t * b)) * (r/b)^n := by
  let f (k : ℕ) (t : ℝ) := (α * echo c z r k t).re - M * exp (-(t * b)) * (r/b)^k
  induction n with
  | zero => simpa only [pow_zero,mul_one]
  | succ n ih =>
    have der (t) (ht : t ∈ Set.Ici T) :
        HasDerivAt (f (n+1)) (-r * f n t) t := by
      have d1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((h.derivative n (hT.trans_le ht)).const_mul α))
      have d2 := ((((hasDerivAt_id' t).mul_const b).neg).exp.const_mul M).mul_const ((r/b)^(n+1))
      convert! d1.sub d2 using 1
      rw [neg_mul (r:ℂ), mul_neg, mul_left_comm α,Complex.reCLM_apply,
        Complex.neg_re,Complex.re_ofReal_mul,pow_succ]
      dsimp [f]
      cash [M * exp (-(t*b)) * (r/b)^n * r]

    have diff : DifferentiableOn ℝ (f (n+1)) (Set.Ici T) :=
      fun t ht => (der t ht).differentiableAt.differentiableWithinAt
    have mono : MonotoneOn (f (n+1)) (Set.Ici T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici T) diff.continuousOn (diff.mono interior_subset)
      intro x hx
      have hx' := interior_subset hx
      rw [(der x hx').deriv]
      cash [h.pos,ih x hx']
    have lim : Tendsto (f (n+1)) atTop (𝓝 0) := by
      unfold f
      have e := (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hb)).const_mul M
      simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp
        ((h.decay (n+1)).const_mul α)).sub (e.mul_const ((r/b)^(n+1)))
    intro t ht
    apply sub_nonpos.mp
    exact ge_of_tendsto lim ((eventually_ge_atTop t).mono (fun x tx => mono ht (ht.trans tx) tx))

end Basis

open scoped BigOperators

lemma cesaro_zero {F : Type} [RCLike F] {s : F} (hs : ‖s‖ ≤ 1) (ne : s ≠ 1) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, s^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := 2 / ‖s-1‖))
  intro k
  rw [Finset.expect_eq_sum_div_card,Finset.card_range,geom_sum_eq ne,
    norm_div,norm_div,RCLike.norm_natCast]
  gcongr
  apply (norm_sub_le ..).trans
  rw [norm_pow,norm_one]
  cash [pow_le_one₀ (norm_nonneg _) hs (n := k)]

open Classical in
lemma cesaro {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, s^n) atTop (𝓝 (if s = 1 then 1 else 0)) := by
  split
  · subst s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [Finset.expect_eq_sum_div_card,hk.ne']
  · exact cesaro_zero hs ‹_›

lemma norm_mean_le {s : Finset I} {f : I → ℂ} {b : ℝ} (ne : s.Nonempty)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖𝔼 i ∈ s, f i‖ ≤ b := by
  rw [Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne), mul_comm,← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ h)

open Classical in
def extracted (c z : I → ℂ) (t : ℝ) (s : ℂ) :=
  ∑' i, if z i = s then c i * pulse (z i) t else 0

variable {r : ℝ}

lemma Basis.extract (h : Basis c z r) {q : ℂ} (hq : ‖q‖ = 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, q^n * echo c z r n t)
      atTop (𝓝 (extracted c z t (q*r))) := by
  classical
  let twist (k : ℕ) (i : I) := 𝔼 n ∈ Finset.range k, q^n * sample c z r n i t
  have sum (k) : HasSum (twist k) (𝔼 n ∈ Finset.range k, q^n * echo c z r n t) := by
    unfold twist
    simp_rw [Finset.expect_eq_sum_div_card]
    exact (hasSum_sum (fun n _ => (h.series n ht).mul_left (q^n))).div_const _

  refine Tendsto.congr (fun k => (sum k).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence h.summable
  · intro i
    have hs : ‖q * (r / z i)‖ ≤ 1 := by rw [norm_mul,hq,one_mul]; exact h.disk i
    have l := (cesaro hs).const_mul (c i * pulse (z i) t)
    have iff : q * (r / z i) = 1 ↔ z i = q*r := by
      rw [← mul_div_assoc,div_eq_one_iff_eq (h.ne i), eq_comm]
    simp only [iff, mul_ite, mul_one,mul_zero] at l
    apply l.congr
    intro k
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun n _ => ?_)
    rw [mul_pow,sample,mul_left_comm]
  · filter_upwards [eventually_gt_atTop 0] with k hk i
    refine norm_mean_le ⟨0,Finset.mem_range.mpr hk⟩ fun n _ => ?_
    rw [norm_mul,norm_pow,hq,one_pow,one_mul]
    exact h.cost n ht i

lemma Basis.law (h : Basis c z r) {T b M σ : ℝ} (hT : 0 < T) (hb : r < b)
    (base : ∀ t ≥ T, ‖echo c z r 0 t‖ ≤ σ * (echo c z r 0 t).re + M * exp (-(t*b)))
    {q v : ℂ} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1) :
    (v * extracted c z T (q*r)).re ≤ σ * (extracted c z T r).re := by
  have tw := (Complex.continuous_re.tendsto _).comp ((h.extract hq hT).const_mul v)
  have ord := ((Complex.continuous_re.tendsto _).comp (h.extract (q := 1) (norm_one) hT)).const_mul σ
  simp only [Function.comp_def,one_pow,one_mul] at tw ord
  have hp := h.pos.trans hb
  have slack := (cesaro_zero (s := r/b) (by cash [h.pos]) (by cash)).const_mul (M * exp (-(T*b)))
  have limit := ord.add slack
  rw [mul_zero,add_zero] at limit
  apply le_of_tendsto_of_tendsto' tw limit
  intro k
  rw [Finset.mul_expect, Complex.re_expect, Complex.re_expect,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro n _

  rw [← sub_le_iff_le_add', ← Complex.re_ofReal_mul, ← Complex.sub_re,
    ← mul_assoc, ← sub_mul]
  refine h.iterate hT hp _ ?_ n T le_rfl
  intro t ht
  rw [sub_mul,Complex.sub_re, Complex.re_ofReal_mul,sub_le_iff_le_add']
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_pow,hv,hq,one_pow,one_mul,one_mul]
  exact base t ht

lemma extracted_ne (t : ℝ) (i : I) (hc : c i ≠ 0)
    (fin : Set.Finite {j | z j = z i}) (eq : ∀ j, z j = z i → c j = c i) :
    extracted c z t (z i) ≠ 0 := by
  classical
  rw [extracted, tsum_eq_sum (s := fin.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => c i * pulse (z i) t) (by
      intro j hj
      have e : z j = z i := fin.mem_toFinset.mp hj
      rw [ite_eq_left e, eq j e, e]), Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
      ⟨i,fin.mem_toFinset.mpr rfl⟩).ne') (mul_ne_zero hc (Complex.exp_ne_zero _))
  · intro j hj
    exact ite_eq_right (fun e => hj (fin.mem_toFinset.mpr e))

/-- Contradiction at a nearest pole. -/
lemma Basis.impossible (h : Basis c z r) {T b M σ : ℝ} (hT : 0 < T) (hb : r < b)
    (base : ∀ t ≥ T, ‖echo c z r 0 t‖ ≤ σ * (echo c z r 0 t).re + M * exp (-(t*b)))
    (absent : σ = 0 ∨ ∀ i, z i ≠ r)
    {i : I} (nearest : ‖z i‖ = r) (hc : c i ≠ 0)
    (fin : Set.Finite {j | z j = z i}) (eq : ∀ j, z j = z i → c j = c i) :
    False := by
  have zero : σ * (extracted c z T r).re = 0 := by
    rcases absent with hz|no
    · rw [hz, zero_mul]
    · simp [extracted,no]
  have ne := extracted_ne T i hc fin eq
  let a := extracted c z T (z i)
  have pos : 0 < ‖a‖ := norm_pos_iff.mpr ne
  have q : ‖z i / r‖ = 1 := by
    rw [norm_div,nearest,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,div_self h.pos.ne']
  have v : ‖‖a‖ / a‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
  have l := h.law hT hb base q v
  rw [zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne'),
    div_mul_cancel₀ _ ne,Complex.ofReal_re] at l
  exact pos.not_ge l

end PoleTest

end OAI.NumberTheory.RankCircuits.DES
