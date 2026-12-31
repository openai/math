module

public import OAI.NumberTheory.Langlands.DepthFlat
public import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reflected profiles in a flat window

For a short exact sequence through a flat middle term, the profiles
of the outer terms are complementary after reflecting the interval.
-/

public section

namespace OAI.NumberTheory.Langlands.Length.Flat
open Depths Set Filter MeasureTheory
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {ℓ : Length C ℝ}
  {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} {d : ℝ}

theorem h_reflect [ℓ.Balanced] (h : ℓ.Flat d Y) (s : ShortExactA f g) (t : ℝ) :
    ℓ.h Z t = ℓ.h Y t - ℓ X + ℓ.h X (d - t) := by
  have a := (ℓ.short_loss_le s h.killed t).trans (min_le_left _ _)
  have b := (ℓ.short_loss_le s h.killed (d-t)).trans (min_le_right _ _)
  have e := h.crooked_zero t
  rw [crooked] at a b e
  rw [sub_sub_cancel] at b
  linarith [ℓ.add s]

variable [ℓ.DepthBounded]

private theorem diff_ae (ℓ : Length C ℝ) [ℓ.DepthBounded] (X : C) :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (ℓ.h X) (ℓ.profile X t) t := by
  filter_upwards [(ℓ.h_mono X).ae_differentiableAt] with t ht
  intro h
  have e := (uniqueDiffWithinAt_Ici t).eq_deriv _
    (ℓ.hasDerivWithinAt_h X h) ht.hasDerivAt.hasDerivWithinAt
  rw [e]
  exact ht.hasDerivAt

theorem profile_reflect (h : ℓ.Flat d Y) (s : ShortExactA f g) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 d)),
      ℓ.profile Z t + ℓ.profile X (d - t) = ℓ.profile Y t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [diff_ae ℓ Z, diff_ae ℓ Y] with t hz hy
  rintro ⟨ht,hd⟩
  have r : HasDerivAt (fun u => ℓ.h X (d-u)) (ℓ.profile Z t - ℓ.profile Y t) t := by
    have eq : (fun u => ℓ.h X (d-u)) = (fun u => ℓ.h Z u - ℓ.h Y u + ℓ X) :=
      funext fun u => by rw [h.h_reflect s]; ring
    rw [eq]
    exact ((hz ht.le).sub (hy ht.le)).add_const _
  have w : HasDerivAt (ℓ.h X) ((ℓ.profile Z t - ℓ.profile Y t) * -1) (d-t) := by
    have c : HasDerivAt (fun u => ℓ.h X (d-u)) (ℓ.profile Z t - ℓ.profile Y t) ((fun u => d-u) (d-t)) :=
      by simpa
    simpa [Function.comp_def] using c.comp _ ((hasDerivAt_id' (d-t)).const_sub d)
  have e := (uniqueDiffWithinAt_Ici _).eq_deriv _
    (ℓ.hasDerivWithinAt_h X (sub_nonneg.mpr hd)) w.hasDerivWithinAt
  linarith

/-- Length of an image after tensoring. The arguments are agnostic
about the particular tensor: use when right exact and with product
profiles on the middle and right terms. -/
theorem rank_tensor (hd : 0 ≤ d) (h : ℓ.Flat d Y) (s : ShortExactA f g)
    {X' Y' Z' : C} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (he : ExactA f' g') (hg : g'.Epic) (hk : Killed d Y')
    (A : C)
    (e₁ : ∀ t, ℓ.profile Y' t = ℓ.profile Y t * ℓ.profile A t)
    (e₂ : ∀ t, ℓ.profile Z' t = ℓ.profile Z t * ℓ.profile A t) :
    ℓ.rk f' = ∫ t in (0:ℝ)..d, ℓ.profile X (d-t) * ℓ.profile A t := by
  have r := ℓ.rk_add he
  rw [rk_epic _ hg] at r
  rw [eq_sub_of_add_eq r, ← ℓ.h_killed hk, ← ℓ.h_killed (hk.epic hg),
    ← integral_profile_zero _ _ hd, ← integral_profile_zero _ _ hd,
    ← intervalIntegral.integral_sub (intervalIntegrable_profile ..) (intervalIntegrable_profile ..),
    intervalIntegral.integral_of_le hd, intervalIntegral.integral_of_le hd]
  apply integral_congr_ae
  filter_upwards [h.profile_reflect s] with t ht
  rw [e₁,e₂,← ht]
  ring

/-- The reflected integral against an ambient profile, minus
that against the quotient, gives the profile product. -/
theorem rank_tensor_sub (hd : 0 ≤ d) (h : ℓ.Flat d Y) (s : ShortExactA f g) (A : C) :
    (∫ t in (0:ℝ)..d, ℓ.profile A (d-t) * ℓ.profile Y t) -
      (∫ t in (0:ℝ)..d, ℓ.profile A (d-t) * ℓ.profile Z t) =
      ∫ t in (0:ℝ)..d, ℓ.profile A t * ℓ.profile X t := by
  have i (B : C) : IntegrableOn (fun t => ℓ.profile A (d-t) * ℓ.profile B t) (Ioc 0 d) := by
    apply (ℓ.intervalIntegrable_profile B 0 d).1.bdd_mul (c := ℓ.profile A 0)
    · exact ((ℓ.profile_anti A).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg ..)]
    exact ℓ.profile_anti A (sub_nonneg.mpr ht.2)
  have u := intervalIntegral.integral_comp_sub_left (a := 0) (b := d)
    (fun t => ℓ.profile A t * ℓ.profile X t) d
  rw [sub_self,sub_zero] at u
  rw [← u]
  simp only [intervalIntegral.integral_of_le hd]
  rw [← integral_sub (i _) (i _)]
  apply integral_congr_ae
  filter_upwards [h.profile_reflect s] with t ht
  rw [← ht]
  ring

end OAI.NumberTheory.Langlands.Length.Flat
