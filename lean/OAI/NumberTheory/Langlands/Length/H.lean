module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.Depths.Trunc
public import OAI.NumberTheory.Langlands.Depths.Shorten

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Prefix length

Basic properties of the cumulative profile function `Length.h`.

In particular:
* applying `T` or `K` restricts to a shorter prefix;
* applying `D` or `DK` deletes a prefix;
* increments can only decrease on subquotients.

Here some statements require balancedness; they need neither faithfulness
nor bounded growth. In the central depth case we show balancedness.
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths
open scoped Ac

section

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)
variable {X Y : C} {t s : ℝ}

theorem h_nonneg (X : C) (t : ℝ) : 0 ≤ ℓ.h X t := ℓ.nonneg _

theorem h_le (X : C) (t : ℝ) : ℓ.h X t ≤ ℓ X := ℓ.epic_le (D t X).proj_epic

theorem h_mono (X : C) : Monotone (ℓ.h X) := fun _ _ h => ℓ.quot_anti (D_anti h X)

theorem h_epic {f : Mor X Y} (hf : f.Epic) (t : ℝ) : ℓ.h Y t ≤ ℓ.h X t :=
  ℓ.epic_le (Tmap_epic t hf)

theorem h_quot (S : Sb X) (t : ℝ) : ℓ.h S.quot t ≤ ℓ.h X t :=
  ℓ.h_epic S.proj_epic t

theorem h_iso (e : IsoA X Y) (t : ℝ) : ℓ.h X t = ℓ.h Y t :=
  ℓ.iso ((Tfun t).iso e)

@[simp] theorem h_bip (X Y : C) (t : ℝ) :
    ℓ.h (Langlands.bip X Y) t = ℓ.h X t + ℓ.h Y t :=
  (ℓ.iso ((Tfun t).bipIso X Y)).trans (ℓ.bip _ _)

theorem sb_D_add_h (X : C) (t : ℝ) :
    ℓ.sb (D t X) + ℓ.h X t = ℓ X :=
  ℓ.sb_add_quot _

theorem sb_D (X : C) (t : ℝ) : ℓ.sb (D t X) = ℓ X - ℓ.h X t :=
  eq_sub_of_add_eq (ℓ.sb_D_add_h X t)

theorem h_killed (hk : Killed t X) : ℓ.h X t = ℓ X := by
  simpa only [hk.D_eq, sb_bot, zero_add] using ℓ.sb_D_add_h X t

@[simp] theorem h_zero_left (t : ℝ) : ℓ.h 0 t = 0 :=
  (ℓ.h_killed (killed_zero t)).trans ℓ.zero

theorem h_nonpos (ht : t ≤ 0) (X : C) : ℓ.h X t = 0 := by
  apply add_left_cancel (a := ℓ.sb (D t X))
  rw [sb_D_add_h, add_zero, D_nonpos ht, sb_top]

@[simp] theorem h_zero (X : C) : ℓ.h X 0 = 0 := ℓ.h_nonpos le_rfl X

@[simp] theorem h_clamp (X : C) (t : ℝ) : ℓ.h X (max t 0) = ℓ.h X t := by
  cases le_total t 0 with
  | inl h => rw [max_eq_right h, h_zero, h_nonpos ℓ h]
  | inr h => rw [max_eq_left h]

/-- `D` deletes the prefix `[0,s)` and translates. -/
theorem h_D (X : C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ℓ.h (D s X).obj t = ℓ.h X (s + t) - ℓ.h X s := by
  apply add_left_cancel (a := ℓ.sb (D t (D s X).obj))
  rw [sb_D_add_h, ← ℓ.sb_push_monic (D s X).incl_monic, ← D_add ht hs, add_comm t]
  rw [← add_sub_assoc, sb_D_add_h, ← sb_D]
  rfl

theorem diff_h_epic {f : Mor X Y} (hf : f.Epic) (hs : 0 ≤ s) (hst : s ≤ t) :
    ℓ.h Y t - ℓ.h Y s ≤ ℓ.h X t - ℓ.h X s := by
  simpa only [h_D ℓ _ hs (sub_nonneg.mpr hst), add_sub_cancel] using
    ℓ.h_epic (Dmap_epic s hf) (t - s)

theorem h_T (X : C) (s t : ℝ) :
    ℓ.h (T s X) t = ℓ.h X (min t s) := by
  rcases le_total s t with h|h
  · rw [ℓ.h_killed ((killed_T s X).mono h), min_eq_right h]
    rfl
  rw [min_eq_left h]
  let S := D s X
  have he := ℓ.sb_push_add S.proj (D t X)
  have hd : S ≤ D t X := D_anti h X
  rw [Sb.ker_proj, inf_eq_right.mpr hd, push_D t S.proj_epic] at he
  rw [ℓ.sb_D _ t, ℓ.sb_D _ t] at he
  rw [add_comm, ← add_sub_assoc, ℓ.sb_add_quot] at he
  exact sub_right_inj.mp he

variable [ℓ.Balanced]

theorem sb_K (X : C) (t : ℝ) : ℓ.sb (K t X) = ℓ.h X t :=
  Balanced.sb_K ..

theorem len_DK (X : C) (t : ℝ) : ℓ (DK t X) = ℓ X - ℓ.h X t := by
  rw [← sb_K]
  exact eq_sub_of_add_eq' (ℓ.sb_add_quot _)

theorem h_monic {f : Mor X Y} (hf : f.Monic) (t : ℝ) : ℓ.h X t ≤ ℓ.h Y t := by
  rw [← sb_K, ← sb_K]
  exact ℓ.monic_le (Kmap_monic t hf)

theorem h_sub (S : Sb X) (t : ℝ) : ℓ.h S.obj t ≤ ℓ.h X t :=
  ℓ.h_monic S.incl_monic t

theorem diff_h_monic {f : Mor X Y} (hf : f.Monic) (hs : 0 ≤ s) (hst : s ≤ t) :
    ℓ.h X t - ℓ.h X s ≤ ℓ.h Y t - ℓ.h Y s := by
  simpa only [h_D ℓ _ hs (sub_nonneg.mpr hst), add_sub_cancel] using
    ℓ.h_monic (Dmap_monic s hf) (t - s)

/-- The increment starting at `s` is at most the increment from zero. -/
theorem diff_h_le (X : C) (hs : 0 ≤ s) (hst : s ≤ t) :
    ℓ.h X t - ℓ.h X s ≤ ℓ.h X (t - s) := by
  simpa only [h_D ℓ _ hs (sub_nonneg.mpr hst), add_sub_cancel] using
    ℓ.h_sub (D s X) (t - s)

theorem h_K (X : C) (s t : ℝ) :
    ℓ.h (K s X).obj t = ℓ.h X (min t s) := by
  rcases le_total s t with h|h
  · rw [ℓ.h_killed ((killed_K s X).mono h), min_eq_right h, ← sb_K]
    rfl
  rw [min_eq_left h, ← sb_K, ← sb_K, ← ℓ.sb_push_monic (K s X).incl_monic]
  rw [← pull_K t (K s X).incl_monic, Mor.push_pull, Sb.range_incl,
    inf_eq_left.mpr (K_mono h X)]

theorem h_DK (X : C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ℓ.h (DK s X) t = ℓ.h X (s + t) - ℓ.h X s := by
  rw [← sb_K, ← sb_K, ← sb_K, add_comm s, K_add ht hs, sb_pull]
  rw [Mor.epic_iff_range.mp (K s X).proj_epic, inf_top_eq, Sb.ker_proj, add_sub_cancel_right]

end

/-- Central scalars give balancedness. -/
theorem balanced_of_tau {C : Ac} [Abel C] [TauDepth C] (ℓ : Length C ℝ) : ℓ.Balanced where
  sb_K X t := by
    apply add_right_cancel (b := ℓ.sb (D t X))
    rw [add_comm (ℓ.h _ _), ℓ.sb_D_add_h, ← tau_range, ← tau_ker]
    exact ℓ.ker_add_rk _

end OAI.NumberTheory.Langlands.Length
