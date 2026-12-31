module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Prox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.Degree.Prox
public import OAI.NumberTheory.Langlands.LMS.Replication
import OAI.NumberTheory.Langlands.GaussianThreshold
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Row.GenericMetric
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Proximal points of generic flags and Gaussian replication

Row-normalized version of proximal points. Replication is preserved via
tensor products and equivariance, using again the dyadic Lindeberg
criterion instead of third moments. We take the needed row cost
invariance and generic convolution explicitly as hypotheses here.
To get tail control we use clipping as in the case with references.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections

namespace ArithmeticIntersections.Arith

open Geometry.Langlands

variable (R : Arith)

section

variable [Coherent R] {A B : Row R.B} {t : ℝ}

/-- Proximal point on a generic row in probability units; for positive time
and square-integrable slopes. -/
def proxAt (t : ℝ) (x : R.generic A) : R.generic A :=
  A.ofScore (A.bdl.degree.proxAt t (A.toScore x))

lemma toScore_proxAt (t : ℝ) (x : R.generic A) :
    A.toScore (R.proxAt t x) = A.bdl.degree.proxAt t (A.toScore x) := rfl


theorem isProxSupport (hA : A.bdl.hn.L2) (ht : 0 < t) (x : R.generic A) :
    IsProxSupport R.rowCost t x (R.proxAt t x) := by
  let y := R.proxAt t x
  have h : IsProxSupport A.bdl.degree.cost t (A.toScore x) (A.toScore y) :=
    A.bdl.degree.isProxSupport hA ht _
  have he (z : R.generic A) :
      ((pairing x z - pairing y z) / t) = A.dim⁻¹ *
        ((pairing (A.toScore x) (A.toScore z) - pairing (A.toScore y) (A.toScore z)) / t) := by
    rw [Row.pairing_toScore, Row.pairing_toScore, ← mul_sub, ← mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀ A.dim_ne_zero, one_mul]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [he, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h.le _) (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le))
  · rw [he, EReal.coe_mul, rowCost, h.eq]

theorem proxAt_act (hA : A.bdl.hn.L2) (hB : B.bdl.hn.L2) (ht : 0 < t)
    (i : A.Iso B) (hi : ∀ x, R.rowCost (R.generic.act i x) = R.rowCost x) (x : R.generic A) :
    R.proxAt t (R.generic.act i x) = R.generic.act i (R.proxAt t x) := by
  refine ((R.isProxSupport hB ht _).eq_of_le ht ?_).symm
  obtain ⟨z, hz⟩ := R.generic.act_surjective i (R.proxAt t (R.generic.act i x))
  rw [← hz, hi, hi, LMS.dist_act, LMS.dist_act]
  exact (R.isProxSupport hA ht x).optimal ht.le z


theorem tendsto_proxAt [IsDense R] (hA : A.bdl.hn.L2) (x : R.generic A) :
    Tendsto (fun t ↦ R.proxAt t x) (𝓝[>] 0) (𝓝 x) :=
  (A.continuous_ofScore.tendsto _).comp (A.bdl.tendsto_proxAt hA (A.toScore x))

private lemma hn_l2 (hA : A.bdl.Neutral) : A.bdl.hn.L2 := by
  change A.bdl.degree.hn.L2
  rw [(R.neutral_degree hA).hn_eq_zero]
  exact (0 : Score2 A.bdl.Cut).l2

private lemma total_zero (hA : A.bdl.Neutral) : A.bdl.degree.total = 0 := by
  rw [Degree.total, (R.neutral_degree hA).2, EReal.toReal_zero]

theorem rk_proxAt (hA : A.bdl.Neutral) (ht : 0 ≤ t) (x : R.generic A) :
    rk (R.proxAt t x) = rk x := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [← Row.mean_toScore, ← Row.mean_toScore, toScore_proxAt,
    Degree.mean_proxAt _ (R.hn_l2 hA) ht, R.total_zero hA, mul_zero, zero_add]

private lemma chop_prox (hA : A.bdl.Neutral) (ht : 0 < t) {x : R.generic A} {s : ℝ}
    (hx : chop 0 x s = x) :
    chop 0 (R.proxAt t x) s = R.proxAt t x := by
  refine (R.isProxSupport (R.hn_l2 hA) ht x).eq_of_le ht
    (add_le_add ((R.rowCost_clip hA ..).2.trans (R.rowCost_clip hA ..).1)
      (EReal.coe_le_coe_iff.mpr ?_))
  gcongr
  simpa only [hx] using BTMetric.dist_chop_le 0 x (R.proxAt t x) s


private lemma prox_tail (hA : A.bdl.Neutral) (ht : 0 < t) (x : R.generic A) {s : ℝ}
    (hs : 0 ≤ s) :
    excTail (displacement 0 (R.proxAt t x)) s ≤ 2 * excTail (displacement 0 x) s := by
  rw [← dist_chop_eq_excTail _ _ hs, ← dist_chop_eq_excTail _ _ hs, two_mul]
  let z := R.proxAt t (chop 0 x s)
  have h : dist (R.proxAt t x) z ≤ dist x (chop 0 x s) :=
    (R.isProxSupport (R.hn_l2 hA) ht x).dist_le (R.isProxSupport (R.hn_l2 hA) ht _) ht
  have hz : chop 0 z s = z := R.chop_prox hA ht
    (chop_eq_self (le_chop ..) (chop_le _ _ hs))
  refine (dist_triangle _ z _).trans (add_le_add h (le_trans ?_ h))
  rw [dist_comm z]
  simpa only [hz] using BTMetric.dist_chop_le 0 (R.proxAt t x) z s

end

theorem proxAt_mul [Ambient R] {A B : Row R.B} (hA : A.bdl.hn.L2) (hB : B.bdl.hn.L2)
    {t : ℝ} (ht : 0 < t) (x : R.generic A) (y : R.generic B) :
    R.proxAt t (R.generic.mul x y) = R.generic.mul (R.proxAt t x) (R.proxAt t y) := by
  apply (A * B).toScore.injective
  rw [toScore_proxAt, Row.toScore_mul, Row.toScore_mul, toScore_proxAt, toScore_proxAt]
  exact A.bdl.proxAt_tensor B.bdl hA hB ht _ _

end ArithmeticIntersections.Arith


namespace LMS.IsReplicated
open Arith

section

variable {R : Arith} [LengthComplete R.G] {A : ℕ → Row R.B}
  {e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)}
  {x y : ∀ n, R.generic (A n)}

lemma mean_toScore (hx : R.generic.IsReplicated e x) (n : ℕ) :
    ((A n).toScore (x n)).mean = 0 := by
  rw [Row.mean_toScore, hx.rk, mul_zero]

lemma isGaussian_law (hx : R.generic.IsReplicated e x) {n : ℕ} (hd : (A n).dim = 1) :
    IsGaussian ((A n).toScore (x n)).law := by
  rw [← Score.diffLaw_zero]
  change IsGaussian (((A n).toScore (x n)).diffLaw ((A n).toScore 0))
  rw [(A n).diffLaw_toScore_of_dim_one hd]
  exact hx.gaussian n

theorem isGaussian_pairLaw (hx : R.generic.IsReplicated e x)
    (hy : R.generic.IsReplicated e y) (hc : R.generic.Convolution)
    {n : ℕ} (hd : (A n).dim = 1) :
    IsGaussian (((A n).toScore (x n)).pairLaw ((A n).toScore (y n))) := by
  apply Score2.isGaussian_pairLaw
  intro t _ _
  rw [← Row.toScore_interp]
  exact (hx.interp hy hc t).isGaussian_law hd

end

variable {R : Arith} [Ambient R] {A : ℕ → Row R.B}
  {e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)}
  {x : ∀ n, R.generic (A n)}


theorem proxAt (hx : R.generic.IsReplicated e x) (hc : R.generic.Convolution)
    (hA : ∀ n, (A n).bdl.Neutral)
    (hi : ∀ n z, R.rowCost (R.generic.act (e n) z) = R.rowCost z)
    {t : ℝ} (ht : 0 < t) :
    R.generic.IsReplicated e (fun n ↦ R.proxAt t (x n)) := by
  have ha n := R.hn_l2 (hA n)
  have hb n : (A n * A n).bdl.hn.L2 := (A n).bdl.hn_l2_tensor _ (ha n) (ha n)
  have hs : R.generic.IsSquare e (fun n ↦ R.proxAt t (x n)) := fun n ↦ by
    rw [← R.proxAt_mul (ha _) (ha _) ht, ← R.proxAt_act (hb _) (ha _) ht _ (hi n), hx.square]
  exact hs.replicated_of_tail hc (fun n ↦ by rw [R.rk_proxAt (hA _) ht.le, hx.rk])
    ((hx.dyadicTail hc).of_le fun s hs ↦
      ⟨s, hs, 2, fun n ↦ R.prox_tail (hA n) ht (x n) hs.le⟩)


theorem threshold (hx : R.generic.IsReplicated e x) (hc : R.generic.Convolution)
    (hA : ∀ n, (A n).bdl.Neutral)
    (hi : ∀ n z, R.rowCost (R.generic.act (e n) z) = R.rowCost z)
    {n : ℕ} (hd : (A n).dim = 1) (s : ℝ) :
    -(A n).bdl.d (((A n).toScore (x n)).ge s) =
      ↑(gaussianPDFReal 0 (dist (x n) 0 ^ 2).toNNReal s) * R.rowCost (x n) := by
  have he : dist ((A n).toScore (x n)) 0 ^ 2 = dist (x n) 0 ^ 2 := by
    simpa [hd] using Row.dist_toScore_sq (x n) 0
  rw [R.rowCost_of_dim_one hd, Degree.cost, mul_neg, ← he]
  exact congrArg Neg.neg ((A n).bdl.degree.gaussian_threshold (R.hn_l2 (hA n))
    (R.total_zero (hA n)) (hx.mean_toScore n)
    (fun _ ht ↦ hx.isGaussian_pairLaw (hx.proxAt hc hA hi ht) hc hd) s)

end LMS.IsReplicated

end OAI.NumberTheory.Langlands
