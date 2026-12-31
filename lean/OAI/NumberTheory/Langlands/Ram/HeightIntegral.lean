module

public import OAI.NumberTheory.Langlands.Ram.UpperSize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.NumberTheory.Langlands.IndexTower
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Herbrand integrals and inequalities
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

open MeasureTheory Set

private lemma integral_left {f d : ℝ → ℝ} (hc : Continuous f) (hd : Monotone d)
    (hg : ∀ x, ∀ᶠ y in 𝓝[<] x, f x - f y = (x - y) * d x)
    (a b : ℝ) : ∫ x in a..b, d x = f b - f a := by
  have k (x) : HasDerivWithinAt (fun y ↦ -f (-y)) (d (-x)) (Ioi x) x := by
    have h : HasDerivAt (fun y ↦ (y-x) * d (-x) - f (-x)) (d (-x)) x := by
      simpa using ((((hasDerivAt_id' x).sub_const x).mul_const (d (-x))).sub_const (f (-x)))
    apply h.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp)
    have ht : Tendsto (fun y ↦ -y) (𝓝[>] x) (𝓝[<] (-x)) :=
      continuous_id'.neg.continuousWithinAt.tendsto_nhdsWithin
        (fun y hy ↦ show -y < -x from neg_lt_neg hy)
    filter_upwards [ht.eventually (hg (-x))] with y hy
    rw [neg_sub_neg] at hy
    linarith
  have h : ∫ y in -b..-a, d (-y) = -f (- -a) - -f (- -b) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hc.comp continuous_id'.neg).neg.continuousOn (fun x _ ↦ k x)
      (Antitone.intervalIntegrable (fun _ _ h ↦ hd (neg_le_neg h)))
  simpa only [intervalIntegral.integral_comp_neg, neg_neg, neg_sub_neg] using h

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma monotone_inv_upperSize : Monotone (fun r ↦ (upperSize K L r : ℝ)⁻¹) :=
  fun _ _ h ↦ inv_anti₀ (by exact_mod_cast upperSize_pos K L _)
    (by exact_mod_cast upperSize_antitone K L h)

lemma intervalIntegrable_inv_upperSize (a b : ℝ) :
    IntervalIntegrable (fun r ↦ (upperSize K L r : ℝ)⁻¹) volume a b :=
  (monotone_inv_upperSize K L).intervalIntegrable

theorem integral_inv_upperSize (a b : ℝ) :
    ∫ r in a..b, (upperSize K L r : ℝ)⁻¹ =
      (psi K L b - psi K L a) / ramIndex K L := by
  rw [sub_div]
  refine integral_left ((psi K L).continuous.div_const (ramIndex K L : ℝ))
    (monotone_inv_upperSize K L) ?_ _ _
  intro r
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hn : (0 : ℝ) < upperSize K L r := by exact_mod_cast upperSize_pos K L r
  filter_upwards [upperSize_slope K L r] with s h
  rw [← sub_div, ← div_eq_mul_inv, div_eq_div_iff he.ne' hn.ne']
  rw [mul_comm, h, mul_comm]

theorem integral_inv_upperSize_height (c : ℝ) :
    ∫ r in -1..c-1, (upperSize K L r : ℝ)⁻¹ = height K L c := by
  rw [integral_inv_upperSize, psi_of_nonpos K L (show (-1 : ℝ) ≤ 0 by norm_num),
    sub_neg_eq_add,height]

/-- ψ lies above its left tangent. -/
theorem psi_tangent (r s : ℝ) :
    upperSize K L s * (psi K L s - psi K L r) ≤ ramIndex K L * (s - r) := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hn : (0 : ℝ) < upperSize K L s := by exact_mod_cast upperSize_pos K L s
  rw [mul_comm, mul_comm (ramIndex K L : ℝ), ← div_le_div_iff₀ he hn,
    ← integral_inv_upperSize, div_eq_mul_inv, ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  rcases le_total r s with h|h
  · exact intervalIntegral.integral_mono_on h (intervalIntegrable_inv_upperSize K L ..)
      intervalIntegrable_const (fun _ hx ↦ monotone_inv_upperSize K L hx.2)
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm s r, neg_le_neg_iff]
  exact intervalIntegral.integral_mono_on h intervalIntegrable_const
    (intervalIntegrable_inv_upperSize K L ..) (fun _ hx ↦ monotone_inv_upperSize K L hx.1)

theorem height_tangent (r s : ℝ) :
    upperSize K L (s-1) * (height K L s - height K L r) ≤ s - r := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  rw [height,height, ← sub_div, add_sub_add_right_eq_sub, ← mul_div_assoc, div_le_iff₀ he,
    mul_comm (s - r)]
  simpa using psi_tangent K L (r-1) (s-1)

lemma upperSize_mul_height_le (c : ℝ) :
    upperSize K L (c-1) * height K L c ≤ c := by
  simpa using height_tangent K L 0 c

lemma id_le_psi (r : ℝ) : r ≤ psi K L r := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  simpa [he] using (le_of_mul_le_mul_left (by simpa using psi_tangent K L r 0 :
    (ramIndex K L : ℝ) * -psi K L r ≤ ramIndex K L * -r) he)

lemma psi_sub_le {r s : ℝ} (h : r ≤ s) :
    psi K L s - psi K L r ≤ ramIndex K L * (s - r) :=
  (le_mul_of_one_le_left (sub_nonneg.mpr ((psi K L).monotone h))
    (by exact_mod_cast upperSize_pos K L s)).trans (psi_tangent K L r s)

lemma upperSize_le (r : ℝ) : upperSize K L r ≤ ramIndex K L := by
  rcases le_total r 0 with h|h
  · exact (upperSize_of_nonpos K L h).le
  simpa using upperSize_antitone K L h

lemma le_psi_sub {r s : ℝ} (h : r ≤ s) :
    s - r ≤ psi K L s - psi K L r := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  rw [← neg_le_neg_iff, neg_sub, neg_sub]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right
    (by exact_mod_cast upperSize_le K L r)
    (sub_nonpos.mpr ((psi K L).monotone h))).trans (psi_tangent K L s r)) he

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra L M] [NormSMulClass L M]

lemma height_mul_extension_le (c : ℝ) :
    upperSize L M (psi K L (c-1)) * height K M c ≤ height K L c := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  rw [height,height, ← psi_trans K L M, ← ramIndex_mul K L M, Nat.cast_mul,
    mul_comm (ramIndex K L : ℝ), ← div_div, ← mul_div_assoc, div_le_div_iff_of_pos_right he]
  simpa [height_add_one] using upperSize_mul_height_le L M (psi K L (c-1)+1)

/-- A small normalized joining cost stays small through arbitrary refinements. -/
theorem size_height_extension_le (c : ℝ) :
    upperSize K M (c-1) * height K M c ≤ upperSize K L (c-1) * height K L c := by
  rw [← upperSize_mul K L M,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (height_mul_extension_le K L M c) (by positivity)

theorem height_extension_le {c : ℝ} (hc : 0 ≤ c) : height K M c ≤ height K L c := by
  by_contra! h
  have hz : 0 ≤ height K L c := by simpa using (height_strictMono K L).monotone hc
  apply h.not_ge
  exact (le_mul_of_one_le_left (hz.trans h.le)
    (by exact_mod_cast upperSize_pos L M _)).trans (height_mul_extension_le K L M c)

end OAI.NumberTheory.Langlands.Ram
