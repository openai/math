module

import Mathlib.MeasureTheory.Group.Integral
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PhaseLaw

/-!
Bounded prices on pairs of complementary slices.

If there are triangles X → A → Y and Y → A → X, the mass of X
is bounded in terms of A alone. Indeed,
`p*(r_X(p) − r_Y(p+1)) ≤ |p|*(r_A(p)+r_A(p+1))`.
Add the same inequality for Y and integrate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
open MeasureTheory Real

variable {C : TriCat} (P : Price C)

private theorem multiply (X : C) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun p => f p * P.r p X) := by
  apply (hf.mul (P.continuous_r X)).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  obtain ⟨a,b,h,k⟩ := P.bounded X
  refine .of_support_subset_isCompact (K := Set.Icc (a-1) b) isCompact_Icc ?_
  have ge : P.Ge a X := fun _ lt => P.high_mono h lt.le
  exact fun p hp =>
    ⟨le_of_not_gt fun lt => hp (P.ge_iff_r.mp ge p (lt_sub_iff_add_lt.mp lt)),
     le_of_not_gt fun lt => hp (P.low_iff_r.mp k p lt)⟩

private theorem interval {X A Y} (t : C.ext X A Y) (p : ℝ) :
    p * (P.r p X - P.r (p+1) Y) ≤ |p| * (P.r p A + P.r (p+1) A) := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  have l := P.r_triangle_right (p+1) t
  rw [add_sub_cancel_right] at l
  constructor
  · linarith only [l,P.r_nonneg p A]
  · linarith only [P.r_triangle_left p t,P.r_nonneg (p+1) A]

private noncomputable def bill (A : C) : ℝ :=
  ∫ p, |p| * P.r p A + |p| * P.r (p+1) A

private theorem moment {X A Y} (t : C.ext X A Y) :
    (∫ p, p * P.r p X) - ((∫ p, p * P.r p Y) - 2 / π * P.mass Y) ≤ bill P A := by
  have i (B) : Integrable (fun p => p * P.r p B) := multiply P _ continuous_id'
  rw [← P.integral_r, ← integral_sub (i Y) (P.integrable_r Y),
    ← integral_add_right_eq_self (fun p => p * P.r p Y - P.r p Y) 1]
  have i' := ((i Y).sub (P.integrable_r Y)).comp_add_right 1
  simp only [Pi.sub_apply] at i'
  rw [← integral_sub (i X) i']
  apply integral_mono ((i X).sub i')
  · have i'' := (multiply P A (continuous_id'.sub (continuous_const (y := 1))).abs).comp_add_right 1
    simp only [Pi.sub_apply, add_sub_cancel_right] at i''
    exact (multiply P A continuous_id'.abs).add i''
  · intro p
    simp only [Pi.sub_apply]
    simpa only [mul_sub, mul_add, add_mul, one_mul, add_sub_cancel_right] using interval P t p

/-- For any pair of triangles through A exhibiting the two cyclic
orders, masses of their terms are bounded in terms of A alone. -/
public theorem complementary_bound (A : C) :
    ∃ k, ∀ {X Y}, C.ext X A Y → C.ext Y A X → P.mass X ≤ k := by
  refine ⟨(2 * bill P A) / (2 / π), ?_⟩
  intro X Y s t
  rw [le_div_iff₀' (by positivity)]
  have nn : 0 ≤ 2 / π * P.mass Y := mul_nonneg (by positivity) (P.mass_nonneg Y)
  linarith only [moment P s, moment P t, nn]

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

