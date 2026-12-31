module

public import OAI.NumberTheory.Langlands.ArchBounds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-!
# Archimedean gamma cost gaps

Use the integral of the kernel difference. This gives all the equilibrium
properties we need (midpoint strict concavity on nonnegative reals,
strict increase there, strict penalty for nonzero imaginary part).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open MeasureTheory Set
open scoped ComplexConjugate

def gapFn (a : ℂ) (x : ℝ) : ℝ :=
  (archKernel (1/2) x - archKernel (1/2+a) x).re

/-- Limiting gap for a single real Gamma shift relative to zero shift. -/
def gap (a : ℂ) : ℝ := ∫ x in Ioi 0, gapFn a x

/-- Paired-shift gap. -/
def gapPair (a : ℂ) : ℝ := gap a + gap (a+1) - gap 1

lemma integrable_gapFn {a : ℂ} (ha : 0 ≤ a.re) :
    IntegrableOn (gapFn a) (Ioi 0) :=
  (integrable_archKernel_sub (by norm_num : 0 < (1/2 : ℂ).re)
    (by rw [Complex.add_re]; exact add_pos_of_pos_of_nonneg (by norm_num) ha)).integrable.re

lemma gap_zero : gap 0 = 0 := by simp [gap, gapFn]

lemma gapPair_zero : gapPair 0 = 0 := by simp [gapPair, gap_zero]

lemma gapFn_eq (a : ℂ) (x : ℝ) :
    gapFn a x =
      (Real.exp (-(1/2)*x) -
        Real.exp (-(1/2+a.re)*x)*Real.cos (a.im*x)) /
      (1 - Real.exp (-2*x)) := by
  rw [gapFn, archKernel, archKernel, ← sub_div]
  rw [show (1 : ℂ) - Complex.exp (-2*x) =
      ((1 - Real.exp (-2*x) : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.sub_re, Complex.exp_re, Complex.exp_re]
  simp

lemma gapFn_real (a x : ℝ) :
    gapFn a x =
      (Real.exp (-(1/2)*x) - Real.exp (-(1/2+a)*x)) / (1 - Real.exp (-2*x)) := by
  simp [gapFn_eq]

lemma gap_conj (a : ℂ) : gap (conj a) = gap a := by
  simp [gap, gapFn_eq]

private lemma integral_lt {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, 0 < x → f x ≤ g x) (h' : ∀ x, 0 < x → x < c → f x < g x) :
    ∫ x in Ioi 0, f x < ∫ x in Ioi 0, g x := by
  rw [← sub_pos, ← integral_sub hg hf]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hg.sub hf)).mpr
  · refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hc)).trans_le (measure_mono ?_)
    exact fun x hx => ⟨(sub_pos.mpr (h' x hx.1 hx.2)).ne', hx.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using sub_nonneg.mpr (h x hx)

private lemma integral_lt' {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ x, 0 < x → f x < g x) :
    ∫ x in Ioi 0, f x < ∫ x in Ioi 0, g x :=
  integral_lt hf hg zero_lt_one (fun x hx => (h x hx).le) (fun x hx _ => h x hx)

variable {a b : ℝ}

lemma gap_lt (ha : 0 ≤ a) (h : a < b) : gap a < gap b := by
  apply integral_lt' (integrable_gapFn ha) (integrable_gapFn (ha.trans h.le))
  intro x hx
  rw [gapFn_real, gapFn_real, div_lt_div_iff_of_pos_right (archDen_pos hx),
    sub_lt_sub_iff_left, Real.exp_lt_exp,
    mul_lt_mul_iff_of_pos_right hx]
  linarith

lemma gap_one_pos : 0 < gap 1 := by
  simpa [gap_zero] using gap_lt le_rfl zero_lt_one

lemma gap_mid (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    gap a + gap b < 2 * gap ((a+b : ℝ) / 2 : ℝ) := by
  have hm : (0:ℝ) ≤ (a+b)/2 := by positivity
  rw [gap, gap, gap, ← integral_add (integrable_gapFn ha) (integrable_gapFn hb),
    ← integral_const_mul]
  refine integral_lt' ((integrable_gapFn ha).add (integrable_gapFn hb))
    ((integrable_gapFn hm).const_mul _) (fun x hx => ?_)
  rw [gapFn_real, gapFn_real, gapFn_real, ← add_div, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (archDen_pos hx)]
  have hn : -(1/2+a)*x ≠ -(1/2+b)*x := by simpa [hx.ne']
  have e := strictConvexOn_exp.2 trivial trivial hn
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at e
  rw [show (1/2)*(-(1/2+a)*x) + (1/2)*(-(1/2+b)*x) =
    -(1/2+(a+b)/2)*x by ring] at e
  linarith

lemma gap_re_lt {z : ℂ} (hz : 0 ≤ z.re) (hne : z.im ≠ 0) : gap z.re < gap z := by
  apply integral_lt (integrable_gapFn (a := (z.re : ℂ)) hz) (integrable_gapFn hz)
    (show 0 < Real.pi / |z.im| by positivity)
  · intro x hx
    rw [gapFn_real, gapFn_eq, div_le_div_iff_of_pos_right (archDen_pos hx),
      sub_le_sub_iff_left]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · intro x hx h
    rw [gapFn_real, gapFn_eq, div_lt_div_iff_of_pos_right (archDen_pos hx),
      sub_lt_sub_iff_left]
    refine mul_lt_of_lt_one_right (Real.exp_pos _) ?_
    rw [← Real.cos_abs, abs_mul, abs_of_pos hx, ← Real.cos_zero]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl _ (by positivity)
    rw [mul_comm]
    exact (lt_div_iff₀ (abs_pos.mpr hne)).mp h |>.le

lemma gap_two (ha : 0 ≤ a) :
    gap ((a+2 : ℝ) : ℂ) - gap a = 1 / (1/2+a) := by
  unfold gap
  rw [← integral_sub (integrable_gapFn (by simp; positivity)) (integrable_gapFn ha)]
  have hneg : -(1/2+a) < 0 := by linarith
  calc
    _ = ∫ x in Ioi 0, Real.exp (-(1/2+a)*x) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [gapFn_real, gapFn_real, ← sub_div, div_eq_iff (archDen_pos hx).ne',
        mul_sub, ← Real.exp_add]
      ring_nf
    _ = _ := by rw [integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, neg_div_neg_eq]

lemma gapPair_step (ha : 0 ≤ a) :
    gapPair ((a+1 : ℝ) : ℂ) = gapPair a + 1 / (a+1/2) := by
  unfold gapPair
  rw [Complex.ofReal_add, Complex.ofReal_one, show (a : ℂ) + 1 + 1 = ((a+2 : ℝ) : ℂ)
    by push_cast; ring, add_comm a (1/2)]
  linarith [gap_two ha]

lemma gapPair_nat (n : ℕ) : gapPair n = rate n false := by
  induction n with
  | zero => simp [gapPair_zero, rate]
  | succ n ih =>
    have e := gapPair_step (Nat.cast_nonneg n)
    push_cast at e
    rw [Nat.cast_succ, e, ih]
    exact (Finset.sum_range_succ _ _).symm

lemma gapPair_conj (a : ℂ) : gapPair (conj a) = gapPair a := by
  rw [gapPair, gapPair, gap_conj, ← gap_conj (a+1), map_add, map_one]

lemma gapPair_lt (ha : 0 ≤ a) (h : a < b) : gapPair a < gapPair b := by
  have h' := gap_lt (show 0 ≤ a+1 by positivity) (show a+1 < b+1 by linarith)
  push_cast at h'
  unfold gapPair
  linarith [gap_lt ha h]

lemma gapPair_re_lt {z : ℂ} (hz : 0 ≤ z.re) (hne : z.im ≠ 0) :
    gapPair z.re < gapPair z := by
  have h := gap_re_lt (z := z+1) (by simp; positivity) (by simpa)
  rw [Complex.add_re, Complex.one_re, Complex.ofReal_add, Complex.ofReal_one] at h
  unfold gapPair
  linarith [gap_re_lt hz hne]

lemma gapPair_mid (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    gapPair a + gapPair b < 2 * gapPair (((a+b)/2 : ℝ) : ℂ) := by
  have h := gap_mid (show 0 ≤ a+1 by positivity) (show 0 ≤ b+1 by positivity)
    (by simpa using hne)
  rw [show (a+1+(b+1))/2 = (a+b)/2+1 by ring] at h
  simp only [Complex.ofReal_add, Complex.ofReal_one] at h
  unfold gapPair
  linarith [gap_mid ha hb hne]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
