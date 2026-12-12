module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Stopping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# A frame-energy cut

On a base disk, suppose analytic frame coefficients F start at 0,
and while the frame entries are ≤ 1, all their derivatives are bounded
by small multiples of the sum of the absolute derivatives of two given
analytic functions L and R with bounded real parts. By cutting, we
can impose ≤ 1 on the whole disk at small loss of target probability.

We use the potential
`‖F‖² + c * (5 - 2 * L.re² - 2 * R.re² - ‖z‖²)`
per entry, nonnegative when |L.re| and |R.re| are bounded by 1.
The derivative hypothesis (with small enough coefficient) implies
superharmonicity: locally we have harmonic support from above. The
`‖z‖²` term supplies strictness to make this argument easy.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Filter Set Metric Real InnerProductSpace
open scoped Topology ComplexConjugate

local notation "D" => closedBall (0 : ℂ) 1

private def bill (c : ℝ) (v l r z : ℂ) :=
  ‖v‖^2 + c * (5 - 2 * l.re^2 - 2 * r.re^2 - ‖z‖^2)

private lemma bill_below {c : ℝ} (hc : 0 ≤ c) {l r z : ℂ}
    (hl : |l.re| ≤ 1) (hr : |r.re| ≤ 1) (hz : z ∈ D) (v : ℂ) :
    ‖v‖ ^ 2 ≤ bill c v l r z := by
  refine le_add_of_nonneg_right (mul_nonneg hc ?_)
  have s {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ (1:ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hz' : |‖z‖| ≤ 1 := by simpa using hz
  linarith only [s hl, s hr, s hz']

private lemma bill_above {c : ℝ} (hc : 0 ≤ c) (l r z : ℂ) :
    bill c 0 l r z ≤ c * 5 := by
  unfold bill
  rw [norm_zero, zero_pow (by decide), zero_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg l.re, sq_nonneg r.re, sq_nonneg ‖z‖]) hc

private def lin (a z : ℂ) := 2 * conj a * z - (‖a‖ : ℂ) ^ 2

private lemma lin_id (a z : ℂ) : (lin a z).re = ‖z‖^2 - ‖z - a‖^2 := by
  rw [lin, ← Complex.ofReal_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
  ring

private lemma twice (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
  rw [sq z, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring

private def support (c : ℝ) (v₀ l₀ r₀ z₀ v l r z : ℂ) :=
  lin v₀ v + c * (5 - (lin l₀ l + l^2) - (lin r₀ r + r^2) - lin z₀ z)

private lemma support_id (c : ℝ) (a b d x v l r z : ℂ) :
    (support c a b d x v l r z).re = bill c v l r z +
      (c * (‖l - b‖^2 + ‖r - d‖^2 + ‖z - x‖^2) - ‖v - a‖^2) := by
  simp only [support, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.re_ofNat, twice, lin_id, bill]
  ring

private lemma increment {F L R : ℂ → ℂ} {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableAt ℂ F x) (hl : DifferentiableAt ℂ L x) (hr : DifferentiableAt ℂ R x)
    (hb : ‖deriv F x‖^2 ≤ c * (‖deriv L x‖^2 + ‖deriv R x‖^2)) :
    ∀ᶠ z in 𝓝 x, ‖F z - F x‖^2 ≤ c * (‖L z - L x‖^2 + ‖R z - R x‖^2 + ‖z - x‖^2) := by
  have t {f : ℂ → ℂ} (h : DifferentiableAt ℂ f x) :=
    h.hasDerivAt.tendsto_slope.norm.pow 2
  have h : ∀ᶠ z in 𝓝[≠] x, ‖slope F x z‖^2 < c * (‖slope L x z‖^2 + ‖slope R x z‖^2 + 1) :=
    (t hf).eventually_lt ((((t hl).add (t hr)).add_const 1).const_mul c) (by linarith)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  by_cases hzx : z = x
  · simp [hzx]
  specialize hz hzx
  simp only [slope_def_field, norm_div, div_pow] at hz
  have hp : 0 < ‖z - x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))
  rw [← add_div, div_add_one hp.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right hp] at hz
  exact hz.le

private lemma bill_continuous {s : Set ℂ} (c : ℝ) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s) :
    ContinuousOn (fun z => bill c (F z) (L z) (R z) z) s := by
  have := hf.continuousOn
  have := hl.continuousOn
  have := hr.continuousOn
  unfold bill; fun_prop

private lemma bill_psh {s : Set ℂ} {c : ℝ} (hc : 0 < c) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s)
    (hb : ∀ z ∈ s, ‖deriv F z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2)) :
    Subharmonic (fun z => -bill c (F z) (L z) (R z) z) s := by
  refine Subharmonic.of_support (bill_continuous _ hf hl hr).neg ?_
  intro x hx
  let g z := support c (F x) (L x) (R x) x (F z) (L z) (R z) z
  have hg : Subharmonic (fun z => -(g z).re) s := by
    refine Subharmonic.harmonicOnNhd (fun z hz => HarmonicAt.neg (AnalyticAt.harmonicAt_re ?_))
    have hfz := hf z hz
    have hlz := hl z hz
    have hrz := hr z hz
    dsimp [g, support, lin]
    fun_prop
  have hx' := interior_subset hx
  have hint : ∀ᶠ z in 𝓝 x, -(g z).re ≤ -bill c (F z) (L z) (R z) z := by
    filter_upwards [increment hc (hf _ hx').differentiableAt (hl _ hx').differentiableAt
      (hr _ hx').differentiableAt (hb x hx')] with z hz
    unfold g
    rw [support_id]
    exact neg_le_neg (le_add_of_nonneg_right (sub_nonneg.mpr hz))
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hx) (eventually_iff.mp hint),
    _, hg.mono inter_subset_left, ?_, fun _ hz => hz.2⟩
  simp [g, support_id]

variable {α : Type} [Fintype α]

private lemma barrier (G : α → ℂ → ℂ) (L R : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ i, AnalyticOnNhd ℂ (G i) D) (h0 : ∀ i, G i 0 = 0)
    (hl : AnalyticOnNhd ℂ L D) (hr : AnalyticOnNhd ℂ R D)
    (hlb : ∀ z ∈ D, |(L z).re| ≤ 1) (hrb : ∀ z ∈ D, |(R z).re| ≤ 1)
    (hb : ∀ z ∈ D, (∀ i, ‖G i z‖ ≤ 1) → ∀ i,
      ‖deriv (G i) z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2)) :
    ∃ V : ℂ → ℝ, ContinuousOn V D ∧ (∀ z ∈ D, 0 ≤ V z) ∧
      Subharmonic (-V) {z ∈ D | V z ≤ 1} ∧ V 0 ≤ (Fintype.card α : ℝ) * (c * 5) ∧
      ∀ z ∈ D, V z ≤ 1 → ∀ i, ‖G i z‖ ≤ 1 := by
  let b i z := bill c (G i z) (L z) (R z) z
  let V z := ∑ i, b i z
  have low z (hz : z ∈ D) (i) : ‖G i z‖^2 ≤ b i z :=
    bill_below hc.le (hlb _ hz) (hrb _ hz) hz _
  have nn z hz i := (sq_nonneg _).trans (low z hz i)
  have good z (hz : z ∈ D) (hv : V z ≤ 1) i : ‖G i z‖ ≤ 1 := by
    refine le_of_sq_le_sq ((low z hz i).trans ?_) zero_le_one
    rw [one_pow]
    exact (Finset.single_le_sum (f := fun i => b i z)
      (fun i _ => nn z hz i) (Finset.mem_univ i)).trans hv
  refine ⟨V, continuousOn_finsetSum _ (fun i _ => bill_continuous _ (hg i) hl hr),
    fun z hz => Finset.sum_nonneg (fun i _ => nn z hz i), ?_, ?_, good⟩
  · have hs : {z ∈ D | V z ≤ 1} ⊆ D := inter_subset_left
    rw [show -V = (fun z => ∑ i, -b i z) by ext; simp [V]]
    exact Subharmonic.sum (fun i _ => bill_psh hc ((hg i).mono hs) (hl.mono hs) (hr.mono hs)
      (fun z hz => hb z hz.1 (good z hz.1 hz.2) i))
  · have hi (i) : b i 0 ≤ c * 5 := by unfold b; rw [h0]; exact bill_above hc.le ..
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))

private lemma normalizedLog {p : ℂ} {f : ℂ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf : AnalyticOnNhd ℂ f D)
    (hb : ∀ z ∈ D, exp (-T) ≤ dist (f z) p ∧ dist (f z) p ≤ exp T) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L D ∧ (∀ z ∈ D, |(L z).re| ≤ 1) ∧
      ∀ z ∈ D, ‖deriv f z‖ / dist (f z) p / T = ‖deriv L z‖ := by
  have hp z hz := (exp_pos _).trans_le (hb z hz).1
  have hn z hz : f z - p ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hp z hz))
  obtain ⟨u, hu, -, he⟩ := liftLog (hf.sub analyticOnNhd_const) hn
    (Complex.exp_log (hn 0 (by simp)))
  have e z hz : Complex.exp (u z) = f z - p := (he z hz).self_of_nhds
  refine ⟨fun z => u z / T, fun z hz => (hu z hz).div_const, ?_, ?_⟩
  · intro z hz
    have h := hb z hz
    rw [dist_eq_norm, ← e z hz, Complex.norm_exp, exp_le_exp, exp_le_exp] at h
    rw [Complex.div_ofReal_re, abs_div, abs_of_pos hT, div_le_one hT]
    exact abs_le.mpr h
  · intro z hz
    have hd := (hu z hz).differentiableAt.hasDerivAt
    have heq := ((hf z hz).differentiableAt.hasDerivAt.sub_const p).unique
      (hd.cexp.congr_of_eventuallyEq (he z hz).symm)
    rw [(hd.div_const (T : ℂ)).deriv, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT, heq, e z hz, norm_mul, ← dist_eq_norm,
      mul_div_cancel_left₀ _ (hp z hz).ne']

private lemma l2 {δ c a b d : ℝ} (hd : 2 * δ^2 = c) (ha : 0 ≤ a)
    (h : a ≤ δ * (b + d)) : a^2 ≤ c * (b^2 + d^2) := by
  apply (pow_le_pow_left₀ ha h 2).trans
  rw [← hd]
  linarith only [sq_nonneg (δ * (b-d))]

private lemma allowance (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > 0, ∃ δ > 0, 2 * δ^2 = c ∧ (N : ℝ) * (c * 5) < min ε 1 := by
  let c := min ε 1 / ((N : ℝ) * 5 + 1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, √(c / 2), by positivity, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    ring
  · have h : c * ((N : ℝ) * 5 + 1) = min ε 1 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hc, h]

variable (α)

/-- Choose the allowable derivative budget δ with only the number of
coefficients and the target accuracy given. -/
public theorem energy (w : StoppingDisks) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {p : Bool → ℂ} {H B : ℝ} {x t : ℂ} {f : ℂ → ℂ},
      0 < B * H → Returns p H B (ε / 2) x t f →
      ∀ G : α → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (G i) D) → (∀ i, G i 0 = 0) →
      (∀ z ∈ D, (∀ i, ‖G i z‖ ≤ 1) → ∀ i,
        ‖deriv (G i) z‖ ≤ δ / (B * H) * ∑ b, ‖deriv f z‖ / dist (f z) (p b)) →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ g 0 = 0 ∧ MapsTo g D (ball 0 1) ∧
        (∀ z ∈ D, ∀ i, ‖G i (g z)‖ ≤ 1) ∧ Returns p H B ε x t (f ∘ g) := by
  obtain ⟨c, hc, δ, hd, hdc, hb⟩ := allowance (Fintype.card α) (half_pos he)
  refine ⟨δ, hd, ?_⟩
  intro p H B x t f hbh hf G hg h0 hder
  have logs (b : Bool) := normalizedLog hbh hf.analytic (fun z hz => hf.core z hz b)
  obtain ⟨L, hl, hlb, hle⟩ := logs true
  obtain ⟨R, hr, hrb, hre⟩ := logs false
  have deriv_sq z (hz : z ∈ D) (hm : ∀ i, ‖G i z‖ ≤ 1) i :
      ‖deriv (G i) z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2) := by
    refine l2 hdc (norm_nonneg _) ((hder z hz hm i).trans_eq ?_)
    rw [Fintype.sum_bool, ← hle _ hz, ← hre _ hz]
    ring
  obtain ⟨V, cv, hvn, hps, hv0, good⟩ := barrier G L R hc hg h0 hl hr hlb hrb deriv_sq
  obtain ⟨hv, hv1⟩ := lt_min_iff.mp (hv0.trans_lt hb)
  obtain ⟨g, hga, hg0, hgm, hgv, hfin⟩ := w.cut hf V cv hvn hv1 hps
  exact ⟨g, hga, hg0, hgm,
    fun z hz => good _ (ball_subset_closedBall (hgm hz)) (hgv z hz).le,
    hfin.mono le_rfl (by linarith)⟩

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
