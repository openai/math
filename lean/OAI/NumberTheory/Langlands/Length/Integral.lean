module

public import OAI.NumberTheory.Langlands.Length.Right
public import OAI.NumberTheory.Langlands.Length.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral representation of prefix length
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths Set MeasureTheory

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.DepthBounded]
variable {X : C} {a b d : ℝ}

theorem hasDerivWithinAt_h (X : C) (ha : 0 ≤ a) :
    HasDerivWithinAt (ℓ.h X) (ℓ.profile X a) (Ici a) a := by
  have e : slope (ℓ.h X) a = ℓ.sec X a := funext fun b => slope_def_field _ _ _
  rw [hasDerivWithinAt_iff_tendsto_slope, e, show Ici a \ {a} = Ioi a from
      Set.ext fun x => show a ≤ x ∧ x ≠ a ↔ a < x from
         ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),
        fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩]
  exact ℓ.tendsto_sec X ha

theorem intervalIntegrable_profile (X : C) (a b : ℝ) :
    IntervalIntegrable (ℓ.profile X) volume a b :=
  (ℓ.profile_anti X).intervalIntegrable

theorem integral_profile (X : C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ t in a..b, ℓ.profile X t = ℓ.h X b - ℓ.h X a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right (ℓ.continuous_h X).continuousOn
    (fun _ hx => (ℓ.hasDerivWithinAt_h X ((le_min ha hb).trans hx.1.le)).mono Ioi_subset_Ici_self)
    (ℓ.intervalIntegrable_profile ..)

theorem integral_profile_zero (X : C) (hb : 0 ≤ b) :
    ∫ t in 0..b, ℓ.profile X t = ℓ.h X b := by
  rw [ℓ.integral_profile X le_rfl hb, h_zero, sub_zero]

private theorem tail (hk : Killed d X) :
    ∀ t ∈ Ioi 0 \ Ioc 0 (max d 0), ℓ.profile X t = 0 :=
  fun _ ht => ℓ.profile_killed (hk.mono ((le_max_left d 0).trans
    (le_of_not_gt fun h => ht.2 ⟨ht.1, h.le⟩)))

theorem integrableOn_profile (hk : Killed d X) :
    IntegrableOn (ℓ.profile X) (Ioi 0) :=
  (ℓ.intervalIntegrable_profile ..).1.of_forall_sdiff_eq_zero measurableSet_Ioi (tail ℓ hk)

theorem integral_profile_total (hk : Killed d X) :
    ∫ t in Ioi 0, ℓ.profile X t = ℓ X := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self (tail ℓ hk),
      ← intervalIntegral.integral_of_le (le_max_right d 0),
      ℓ.integral_profile_zero X (le_max_right ..), ℓ.h_clamp, ℓ.h_killed hk]

end OAI.NumberTheory.Langlands.Length
