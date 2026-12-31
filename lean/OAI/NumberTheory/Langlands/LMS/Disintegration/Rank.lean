module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Ranks under disintegration

Ranks and gap functions are averages. Under sample purity, centering is equivalent
to almost sure vanishing of the sample rank: the tensor-square criterion measures
its second moment.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

namespace Disintegration

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (d : Disintegration S μ L) {A : Row C} {x y : S A} {f g : (i : Ω) → L i A}

private lemma rk_aux (x : S A) :
    (dist (shift x 1) 0 ^ 2 - dist x 0 ^ 2 - 1) / 2 = rk x := by
  rw [BTMetric.dist_shift_left_sq, mass, rk_zero]
  ring

variable {d} in
lemma Rel.avg_rk (hx : d.Rel x f) :
    Average μ (rk x) (fun i => rk (f i)) := by
  simpa only [rk_aux] using ((((hx.shift 1).avg_dist_zero_sq.sub
    hx.avg_dist_zero_sq).sub (.const 1)).div_const 2)

lemma avg_rk (x : S A) :
    Average μ (rk x) (fun i => rk (d.rep x i)) :=
  (d.rel_rep x).avg_rk

variable {d} in
lemma Rel.avg_gap (hx : d.Rel x f) (hy : d.Rel y g) :
    Average μ (gap x y) (fun i => gap (f i) (g i)) :=
  hx.avg_rk.sub (hx.inf hy).avg_rk

lemma avg_gap (x y : S A) :
    Average μ (gap x y) (fun i => gap (d.rep x i) (d.rep y i)) :=
  (d.rel_rep x).avg_gap (d.rel_rep y)

lemma two_copy [S.Pure] (x : S A) :
    (dist (S.mul x x) 0 ^ 2 - 2 * dist x 0 ^ 2) / 2 = rk x ^ 2 := by
  have h : S.Centered (shift x (-rk x)) := Pure.centered _ (by simp [rk_shift])
  unfold Centered at h
  rw [S.shift_mul, ← S.act_mulComm (shift x _) x, S.shift_mul, S.act_shift, S.act_mulComm,
    shift_shift, BTMetric.dist_shift_left_sq, S.rk_mul, BTMetric.dist_shift_left_sq,
    rk_zero, rk_zero, mass, mass] at h
  linear_combination h / 2

variable [∀ i, (L i).Pure]

variable {d} in
lemma Rel.avg_rk_sq (hx : d.Rel x f) :
    Average μ ((dist (S.mul x x) 0 ^ 2 - 2 * dist x 0 ^ 2) / 2)
      (fun i => rk (f i) ^ 2) := by
  refine ((((hx.mul hx).avg_dist_zero_sq).sub
    (hx.avg_dist_zero_sq.const_mul 2)).div_const 2).congr ?_
  exact .of_forall fun i => two_copy (f i)

variable {d} in
lemma Rel.centered_iff (hx : d.Rel x f) :
    S.Centered x ↔ ∀ᵐ i ∂μ, rk (f i) = 0 := by
  simpa [Centered, sub_eq_zero] using (hx.avg_rk_sq.zero_iff
    (.of_forall fun _ => sq_nonneg _))

lemma centered_iff (x : S A) :
    S.Centered x ↔ ∀ᵐ i ∂μ, rk (d.rep x i) = 0 :=
  (d.rel_rep x).centered_iff

end Disintegration

end OAI.NumberTheory.Langlands.LMS
