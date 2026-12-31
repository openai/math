module

public import OAI.NumberTheory.Langlands.Length.Sec
public import OAI.NumberTheory.Langlands.Length.Short

import OAI.NumberTheory.Langlands.Length.Right
import Mathlib.Tactic.Linarith

/-!
# Profile identities

For the depth profile, the right derivative of prefix length.

* Monotonicity on subquotients.
* Truncations by `T`, `K`; translations by `D`, `DK`.
* Flat profile.

In the other direction, we can recover prefix lengths from profiles. See
`Recover` and `Integral`.
-/

public section

namespace OAI.NumberTheory.Langlands.Length
open Filter Topology Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.DepthBounded]
variable {X Y Z : C} {s t d : ℝ}

theorem profile_le_of_diff_le (h : ∀ a b, 0 ≤ a → a ≤ b →
    ℓ.h X b - ℓ.h X a ≤ ℓ.h Y b - ℓ.h Y a) (t : ℝ) :
    ℓ.profile X t ≤ ℓ.profile Y t := by
  rw [← ℓ.profile_clamp X, ← ℓ.profile_clamp Y]
  refine ℓ.profile_le (le_max_right ..) fun u hu => le_trans ?_ (ℓ.sec_le_profile Y
    (le_max_right ..) hu)
  exact div_le_div_of_nonneg_right (h _ u (le_max_right ..) hu.le) (sub_nonneg.mpr hu.le)

theorem profile_monic {f : Mor X Y} (hf : f.Monic) (t : ℝ) :
    ℓ.profile X t ≤ ℓ.profile Y t :=
  ℓ.profile_le_of_diff_le (fun _ _ => ℓ.diff_h_monic hf) t

theorem profile_epic {f : Mor X Y} (hf : f.Epic) (t : ℝ) :
    ℓ.profile Y t ≤ ℓ.profile X t :=
  ℓ.profile_le_of_diff_le (fun _ _ => ℓ.diff_h_epic hf) t

theorem profile_iso (e : IsoA X Y) (t : ℝ) : ℓ.profile X t = ℓ.profile Y t :=
  le_antisymm (ℓ.profile_monic e.hom_monic t) (ℓ.profile_epic e.hom_epic t)

theorem profile_sub (S : Sb X) (t : ℝ) : ℓ.profile S.obj t ≤ ℓ.profile X t :=
  ℓ.profile_monic S.incl_monic t

theorem profile_quot (S : Sb X) (t : ℝ) : ℓ.profile S.quot t ≤ ℓ.profile X t :=
  ℓ.profile_epic S.proj_epic t

theorem profile_killed (hk : Killed t X) : ℓ.profile X t = 0 := by
  rw [← ℓ.profile_clamp X]
  refine le_antisymm (ℓ.profile_le (le_max_right ..) fun u hu => ?_)
    (ℓ.profile_nonneg ..)
  rw [sec, ℓ.h_killed (hk.mono (le_max_left t 0)),
    ℓ.h_killed (hk.mono ((le_max_left ..).trans hu.le)), sub_self, zero_div]

@[simp] theorem profile_zero_left (t : ℝ) : ℓ.profile 0 t = 0 :=
  ℓ.profile_killed (killed_zero t)

theorem profile_local (ht : 0 ≤ t) (htd : t < d)
    (h : ∀ u, t ≤ u → u ≤ d → ℓ.h X u = ℓ.h Y u) :
    ℓ.profile X t = ℓ.profile Y t := by
  refine tendsto_nhds_unique (ℓ.tendsto_sec X ht) ((ℓ.tendsto_sec Y ht).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT htd] with u hu
  rw [sec, sec, h u hu.1.le hu.2, h t le_rfl htd.le]

theorem profile_T (X : C) (d t : ℝ) :
    ℓ.profile (T d X) t = if max t 0 < d then ℓ.profile X t else 0 := by
  rw [← ℓ.profile_clamp (T d X), ← ℓ.profile_clamp X]
  split
  · exact ℓ.profile_local (le_max_right ..) ‹_› fun u _ hud =>
      (ℓ.h_T X d u).trans (congrArg _ (min_eq_left hud))
  · exact ℓ.profile_killed ((killed_T d X).mono (le_of_not_gt ‹_›))

theorem profile_K (X : C) (d t : ℝ) :
    ℓ.profile (K d X).obj t = if max t 0 < d then ℓ.profile X t else 0 := by
  rw [← ℓ.profile_clamp (K d X).obj, ← ℓ.profile_clamp X]
  split
  · exact ℓ.profile_local (le_max_right ..) ‹_› fun u _ hud =>
      (ℓ.h_K X d u).trans (congrArg _ (min_eq_left hud))
  · exact ℓ.profile_killed ((killed_K d X).mono (le_of_not_gt ‹_›))

theorem profile_translate (hs : 0 ≤ s)
    (h : ∀ u, 0 ≤ u → ℓ.h Y u = ℓ.h X (s + u) - ℓ.h X s)
    (ht : 0 ≤ t) :
    ℓ.profile Y t = ℓ.profile X (s + t) := by
  refine tendsto_nhds_unique (ℓ.tendsto_sec_add Y ht)
    ((ℓ.tendsto_sec_add X (add_nonneg hs ht)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [sec, sec, h t ht, h (t + u) (add_nonneg ht hu.le)]
  rw [sub_sub_sub_cancel_right, ← add_assoc, add_sub_cancel_left, add_sub_cancel_left]

theorem profile_D (X : C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ℓ.profile (D s X).obj t = ℓ.profile X (s + t) :=
  ℓ.profile_translate hs (fun _ => ℓ.h_D X hs) ht

theorem profile_DK (X : C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ℓ.profile (DK s X) t = ℓ.profile X (s + t) :=
  ℓ.profile_translate hs (fun _ => ℓ.h_DK X hs) ht

theorem profile_split (h : ∀ u, ℓ.h X u = ℓ.h Y u + ℓ.h Z u) (t : ℝ) :
    ℓ.profile X t = ℓ.profile Y t + ℓ.profile Z t := by
  rw [← ℓ.profile_clamp X, ← ℓ.profile_clamp Y, ← ℓ.profile_clamp Z]
  have ht := le_max_right t (0 : ℝ)
  refine tendsto_nhds_unique (ℓ.tendsto_sec X ht)
    (((ℓ.tendsto_sec Y ht).add (ℓ.tendsto_sec Z ht)).congr fun u => ?_)
  rw [sec, sec, sec, h, h, ← add_div, add_sub_add_comm]

@[simp] theorem profile_bip (X Y : C) (t : ℝ) :
    ℓ.profile (bip X Y) t = ℓ.profile X t + ℓ.profile Y t :=
  ℓ.profile_split (ℓ.h_bip X Y) t

theorem profile_zero_mono (h : ∀ u, 0 ≤ u → ℓ.h X u ≤ ℓ.h Y u) :
    ℓ.profile X 0 ≤ ℓ.profile Y 0 := by
  refine ℓ.profile_le le_rfl fun u hu => le_trans ?_ (ℓ.sec_le_profile Y le_rfl hu)
  simp only [sec, h_zero, sub_zero]
  exact div_le_div_of_nonneg_right (h u hu.le) hu.le

theorem profile_zero_exact {f : Mor X Y} {g : Mor Y Z} (H : ExactA f g) :
    ℓ.profile Y 0 ≤ ℓ.profile X 0 + ℓ.profile Z 0 := by
  rw [← profile_bip]
  exact ℓ.profile_zero_mono fun u _ => (ℓ.h_exact_le H u).trans_eq (ℓ.h_bip ..).symm

theorem profile_zero_le_iff (X : C) (r : ℝ) :
    ℓ.profile X 0 ≤ r ↔ ∀ t, ℓ.h X t ≤ max t 0 * r := by
  constructor
  · intro h t
    rw [mul_comm]
    exact (ℓ.h_le_profile_mul X t).trans
      (mul_le_mul_of_nonneg_right h (le_max_right ..))
  · intro h
    refine ℓ.profile_le le_rfl fun u hu => ?_
    rw [sec, h_zero, sub_zero, sub_zero, div_le_iff₀ hu, mul_comm]
    simpa only [max_eq_left hu.le] using h u

theorem profile_of_linear {r : ℝ}
    (h : ∀ t, ℓ.h X t = max (min t d) 0 * r) (t : ℝ) :
    ℓ.profile X t = if max t 0 < d then r else 0 := by
  rw [← ℓ.profile_clamp X]
  let s := max t 0
  have hs : 0 ≤ s := le_max_right ..
  refine tendsto_nhds_unique (ℓ.tendsto_sec X hs) ?_
  rcases lt_or_ge s d with hsd|hsd
  · rw [ite_eq_left hsd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hsd] with u hu
    rw [sec, h, h, min_eq_left hu.2, min_eq_left hsd.le, max_eq_left hs,
      max_eq_left (hs.trans hu.1.le), eq_div_iff (sub_pos.mpr hu.1).ne']
    ring
  · rw [ite_eq_right hsd.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [sec, h, h, min_eq_right (hsd.trans (le_of_lt hu)), min_eq_right hsd, sub_self,
      zero_div]

namespace Flat
variable {ℓ}

theorem linear_profile (hx : ℓ.Flat d X) (t : ℝ) :
    ℓ.h X t = max (min t d) 0 * ℓ.profile X 0 := by
  obtain ⟨r, hr⟩ := hx.linear
  rw [hr, ℓ.profile_of_linear hr 0, max_self]
  rcases lt_or_ge 0 d with hd|hd
  · rw [ite_eq_left hd]
  · rw [max_eq_right ((min_le_right _ _).trans hd), zero_mul, zero_mul]

theorem profile_eq (hx : ℓ.Flat d X) (t : ℝ) :
    ℓ.profile X t = if max t 0 < d then ℓ.profile X 0 else 0 :=
  ℓ.profile_of_linear hx.linear_profile t

theorem len_eq (hx : ℓ.Flat d X) : ℓ X = max d 0 * ℓ.profile X 0 := by
  rw [← ℓ.h_killed hx.killed, hx.linear_profile d, min_self]

end Flat

end OAI.NumberTheory.Langlands.Length
