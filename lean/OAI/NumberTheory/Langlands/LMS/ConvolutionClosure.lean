module

public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.GapPotential
import OAI.NumberTheory.Langlands.LMS.ProductPotential
import OAI.NumberTheory.Langlands.LMS.ConvMoment

/-!
# Pure system criterion via tensor convolution

Closes ConvolutionAPI. See `GapPotential`, `ProductPotential`.

Let Z,A,B be points on a tensor, with displacements Z→A on
left factor only, B→Z on right only. Form V(a,b) the product
of call prices on Z→A and Z→B. The cross metric formula in
a pure system puts V in the form of `GapPotential.isPotential`.
On the other hand the independent-pair overlap reconstruction
is unique, so our mixed rank gaps agree with the independent
overlaps for all cutoffs. Removing cutoffs identifies calls
on B→A with those of the convolution.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open GapPotential _root_.MeasureTheory Filter Topology BTMetric

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

namespace ConvolutionProof

open Geometry.Langlands Probability.Langlands

private theorem prob (x x' : S A) : IsProbabilityMeasure (displacement x x') := by
  rw [isProbabilityMeasure_iff_real, displacement_univ, S.mass]

section
variable [S.Pure]
variable (x x' : S A) (y y' : S B)

-- first the general pure-system cross formula
private theorem mixedEq (u : S A) (w : S B) :
    ((dist (S.mul u y') (S.mul x y')) ^ 2 +
      (dist (S.mul x w) (S.mul x y')) ^ 2 -
      (dist (S.mul u y') (S.mul x w)) ^ 2) / 2 =
    (rk u - rk x) * (rk w - rk y') := by
  rw [S.dist_mul_left, S.dist_mul_right, S.dist_mul_sq_of_pure, dist_comm w]
  ring


private theorem f_eq :
    f (S.mul x y') (S.mul x' y') (S.mul x y) =
      ProductPotential.f (displacement x x') (displacement y y') := by
  have := prob S x x'
  have := prob S y y'
  refine ProductPotential.unique (integrable_displacement x x') (integrable_displacement y y')
    (GapPotential.isPotential _ _ _ fun a b => ?_)
  have hi :
      above (S.mul x y') (S.mul x' y') a = S.mul (above x x' a) y' := by
    rw [above, above, S.mul_sup_left, S.shift_mul]
  have hj :
      above (S.mul x y') (S.mul x y) b = S.mul x (above y' y b) := by
    rw [above, above, S.mul_sup_right, S.mul_shift]
  rw [ProductPotential.V, map_neg_displacement, callPayoff_displacement,
    callPayoff_displacement, hi, hj]
  simp only [← dist_eq_d₂]
  rw [mixedEq, rk_above, rk_above]

private theorem conv : S.Convolution := by
  intro A B x x' y y'
  have := prob S x x'
  have := prob S y y'
  have i := integrable_displacement x x'
  have j := integrable_displacement y y'
  apply displacement_eq _ _ (ProductPotential.integrable_conv i j)
  intro s
  -- Both quantities within a call price at t (→0) of the same expression
  have hlim : Tendsto (fun t : ℝ => callPayoff (displacement y y') t +
      callPayoff (displacement y y') t) atTop (𝓝 0) := by
    simpa using (tendsto_callPayoff_atTop j).add (tendsto_callPayoff_atTop j)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto' hlim fun t => ?_
  have h := GapPotential.estimate (S.mul x y') (S.mul x' y') (S.mul x y) s t
  rw [f_eq, ← S.shift_mul x y', S.gap_mul_left, ← callPayoff_displacement x x',
    ← S.mul_shift x y t, S.gap_mul_right, ← callPayoff_displacement y y', abs_sub_comm] at h
  exact (abs_sub_le ..).trans (add_le_add (ProductPotential.estimate i j s t) h)

end

private theorem pure_of_conv (hc : S.Convolution) : S.Pure where
  centered {A} x hx := by
    have := prob S x 0
    unfold Centered
    rw [dist_eq_d₂, dist_eq_d₂, ← integral_sq_displacement, ← integral_sq_displacement]
    have he := hc x 0 x 0
    rw [S.mul_zero_zero] at he
    rw [he, ConvMoment.second (memLp_displacement ..) (memLp_displacement ..),
      integral_displacement, S.rk_zero, hx]
    ring

end ConvolutionProof

open ConvolutionProof in
public theorem convolutionAPI : ConvolutionAPI :=
  fun S => ⟨pure_of_conv S, fun _ => conv S⟩

end OAI.NumberTheory.Langlands.LMS
