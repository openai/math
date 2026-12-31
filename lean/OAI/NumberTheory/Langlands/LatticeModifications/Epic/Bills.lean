module

public import OAI.CategoryTheory.Langlands.ReductionTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.WinProfile

/-!
# A convolution bound
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open CategoryTheory.Langlands
open MeasureTheory (volume)
open scoped Ac

variable [GenericSeed.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [(len C).DepthBounded]
variable {A B : FB C} {w : ℝ}


lemma reserve_profile {s : Sb (win w A)} {K : Sb (gen C A)} (hs : s ≤ genRed w K) (t : ℝ) :
    (len C).profile s.obj t ≤ rk K := by
  obtain ⟨X,_,i,_,h,rfl⟩ := gen_lift_cut K
  rw [genRed_range h.mono] at hs
  refine ((len C).profile_monic (Sb.ofLE_monic hs) t).trans <|
    ((len C).profile_epic (Mor.factor_epic _) t).trans ?_
  rw [Length.profile_win]
  split
  · change _ ≤ (len (FG C)).rk _
    rw [Length.rk_monic _ h.mono.gen, len_gen]
  · exact (len (FG C)).nonneg _

open intervalIntegral in
lemma convolution_lower (hw : 0 ≤ w) {x : Sb (win w A)} {y : Sb (win w B)}
    {K : Sb (gen C A)} {L : Sb (gen C B)}
    (hx : x ≤ genRed w K) (hy : y ≤ genRed w L) :
    rk L * rk x + rk K * rk y - w * rk K * rk L ≤
      ∫ t in 0..w, (len C).profile x.obj (w-t) * (len C).profile y.obj t := by
  let f t := (len C).profile x.obj (w-t)
  let g t := (len C).profile y.obj t
  have mf : Monotone f :=
    ((len C).profile_anti _).comp (show Antitone (w - ·) from fun _ _ h => sub_le_sub_left h _)
  have mg : Antitone g := (len C).profile_anti _
  have if' : IntervalIntegrable f volume 0 w := mf.intervalIntegrable
  have ig : IntervalIntegrable g volume 0 w := mg.intervalIntegrable
  have prod : IntervalIntegrable (fun t => f t * g t) volume 0 w := by
    refine (ig.const_mul (rk K)).mono_fun
      (mf.measurable.mul mg.measurable).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (show 0 ≤ f t from (len C).profile_nonneg ..),
      Real.norm_of_nonneg (show 0 ≤ rk K from (len (FG C)).nonneg _)]
    exact reserve_profile hx _
  have left : ∫ t in 0..w, f t = rk x := by
    unfold f
    rw [integral_comp_sub_left, sub_self, sub_zero, Length.integral_profile_zero _ _ hw,
      Length.h_killed _ ((killed_win _ _).sub _)]
    rfl
  have right : ∫ t in 0..w, g t = rk y := by
    unfold g
    rw [Length.integral_profile_zero _ _ hw, Length.h_killed _ ((killed_win _ _).sub _)]
    rfl
  calc
    _ = ∫ t in 0..w, rk L * f t + rk K * g t - rk K * rk L := by
      rw [integral_sub ((if'.const_mul _).add (ig.const_mul _)) intervalIntegrable_const,
        integral_add (if'.const_mul _) (ig.const_mul _), integral_const_mul,
        integral_const_mul, left, right, integral_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      refine integral_mono hw (((if'.const_mul _).add (ig.const_mul _)).sub
        intervalIntegrable_const) prod (fun t => ?_)
      change rk L * f t + rk K * g t - rk K * rk L ≤ f t * g t
      have hx' : f t ≤ rk K := reserve_profile hx _
      have hy' : g t ≤ rk L := reserve_profile hy _
      nlinarith

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
