module

public import OAI.NumberTheory.Langlands.PNT.Intervals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Partial summation in log-time. The integrand uses the strict cumulative sum, so at the
right endpoint either choice of cumulative window contains all the atoms needed.
-/

public section

namespace OAI.NumberTheory.Langlands.PNT.Size
open Real Set MeasureTheory

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S : Size ι) (w : ι → E) {a b : ℝ} {J : Set ℝ} {g : ℝ → ℝ}

private lemma integrable_indicator (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (x : ℝ) (v : E) :
    IntervalIntegrable ((Ioi x).indicator (fun t => g t • v)) volume a b := by
  have h := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab
    (hg.smul (continuousOn_const (c := v)))
  exact ⟨h.1.indicator measurableSet_Ioi, h.2.indicator measurableSet_Ioi⟩

private lemma strict_eq (hJ : Cut b J) (g : ℝ → ℝ) {t : ℝ} (ht : t ≤ b) :
    g t • S.total w (Iio t) =
      ∑ i ∈ S.window J, (Ioi (S.L i)).indicator (fun u => g u • S.L i • w i) t := by
  classical
  have he : S.window (Iio t) = {i ∈ S.window J | S.L i < t} := by
    ext i
    rw [S.mem_window bddAbove_Iio, Finset.mem_filter, S.mem_window hJ.bddAbove, mem_Iio]
    exact (and_iff_right_of_imp fun h => hJ.lower (h.trans_le ht)).symm
  rw [total, he, Finset.smul_sum, Finset.sum_filter]
  simp only [Set.indicator, mem_Ioi]

lemma intervalIntegrable_smul_total (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t • S.total w (Iio t)) volume a b := by
  have h := IntervalIntegrable.sum (S.window (Iic b))
    (fun i _ => integrable_indicator hab hg (S.L i) (S.L i • w i))
  refine IntervalIntegrable.congr ?_ h
  rw [uIoc_of_le hab]
  intro t ht
  rw [Finset.sum_apply]
  exact (S.strict_eq w (Cut.closed b) g ht.2).symm

variable [CompleteSpace E]

private lemma indicator_eval {x : ℝ} (hx : x ∈ Icc a b) (hg : ContinuousOn g (Icc a b))
    (F : ℝ → ℝ) (hF : ∀ u ∈ Icc a b, HasDerivAt F (g u) u) (v : E) :
    ∫ t in a..b, (Ioi x).indicator (fun u => g u • v) t =
      (F b - F x) • v := by
  rw [intervalIntegral.integral_of_le (hx.1.trans hx.2), setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, max_eq_right hx.1, ← intervalIntegral.integral_of_le hx.2,
    intervalIntegral.integral_smul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · rw [uIcc_of_le hx.2]
    exact fun u hu => hF u ⟨hx.1.trans hu.1, hu.2⟩
  · exact ContinuousOn.intervalIntegrable_of_Icc hx.2
      (hg.mono fun _ hu => ⟨hx.1.trans hu.1, hu.2⟩)

/-- Partial summation starting below (or at) the first log-norm. -/
lemma abel (hab : a ≤ b) (ha : ∀ i, a ≤ S.L i) (hJ : Cut b J)
    (hg : ContinuousOn g (Icc a b)) (F : ℝ → ℝ) (hF : ∀ u ∈ Icc a b, HasDerivAt F (g u) u) :
    ∑ i ∈ S.window J, F (S.L i) • S.L i • w i =
      F b • S.total w J - ∫ t in a..b, g t • S.total w (Iio t) := by
  have he : ∫ t in a..b, g t • S.total w (Iio t) =
      ∑ i ∈ S.window J, (F b - F (S.L i)) • S.L i • w i := by
    calc
      _ = ∫ t in a..b, ∑ i ∈ S.window J,
          (Ioi (S.L i)).indicator (fun u => g u • S.L i • w i) t := by
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le hab]
            exact fun _ ht => S.strict_eq w hJ g ht.2
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum
          (fun i _ => integrable_indicator hab hg (S.L i) (S.L i • w i))]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have h := hJ.upper ((S.mem_window hJ.bddAbove).mp hi)
        exact indicator_eval ⟨ha i, h⟩ hg F hF _
  rw [he]
  simp only [sub_smul, Finset.sum_sub_distrib, total, Finset.smul_sum, sub_sub_cancel]

end OAI.NumberTheory.Langlands.PNT.Size
