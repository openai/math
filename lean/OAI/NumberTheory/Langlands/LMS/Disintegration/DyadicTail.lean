module

public import OAI.NumberTheory.Langlands.LMS.Replication
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.SquareChain

/-! # Dyadic tails from disintegrated Gaussian replication -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Disintegration

open Geometry.Langlands Probability.Langlands
open ProbabilityTheory _root_.MeasureTheory

variable {C : Ac} [Tensor C] [Rows C]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : LMS C} {L : Ω → LMS C}
    (d : Disintegration S μ L)

private theorem scale {A B} {x : S A} {y : S B} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ i ∂μ, (displacement 0 (d.rep x i)).map (a * ·) = displacement 0 (d.rep y i)) :
    (displacement 0 x).map (a * ·) = displacement 0 y := by
  refine (displacement_eq _ _ ?_ (fun s => ?_)).symm
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (integrable_displacement ..).const_mul _
  obtain ⟨t,rfl⟩ : ∃ t, s = a*t := ⟨s / a, (mul_div_cancel₀ _ ha.ne').symm⟩
  rw [callPayoff_map_mul _ ha.le, callPayoff_displacement]
  refine (((d.rel_rep x).avg_gap ((d.rel_zero _).shift t)).const_mul a).eq
    ((d.rel_rep y).avg_gap ((d.rel_zero _).shift (a*t))) ?_
  filter_upwards [h] with i hi
  rw [← callPayoff_displacement, ← callPayoff_displacement, ← hi,
    callPayoff_map_mul _ ha.le]

theorem dyadicTail_displacement {A : ℕ → Row C}
    {e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)}
    {x : ∀ n, S (A n)} (hx : S.IsSquare e x) (hc : ∀ i, (L i).Convolution)
    (hg : ∀ n, ∀ᵐ i ∂μ, displacement 0 (d.rep (x n) i) =
      gaussianReal 0 (dist (d.rep (x n) i) 0 ^ 2).toNNReal) :
    DyadicTail (fun n => displacement 0 (x n)) := by
  have he (n : ℕ) : ∀ᵐ i ∂μ, (L i).act (e n)
      ((L i).mul (d.rep (x (n+1)) i) (d.rep (x (n+1)) i)) = d.rep (x n) i := by
    have hm := d.rel_rep (x (n+1))
    rw [← hx n]
    exact ((hm.mul hm).act (e n)).mono (fun _ h => h.symm)
  refine DyadicTail.of_scaled (memLp_displacement 0 (x 0)) fun n => scale d (by positivity) ?_
  filter_upwards [ae_all_iff.mpr hg, ae_all_iff.mpr he] with i hg he
  refine IsReplicated.map_sqrt (x := fun k => d.rep (x k) i) ⟨he, fun k => ?_, fun k => ?_⟩ (hc i) n
  · simpa [hg] using (integral_displacement 0 (d.rep (x k) i)).symm
  · rw [hg]
    infer_instance

end OAI.NumberTheory.Langlands.LMS.Disintegration
