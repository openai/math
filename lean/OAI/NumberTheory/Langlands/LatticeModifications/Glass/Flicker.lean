module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelTail

/-!
# Cost in a cropped layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

variable {X : C}

local notation "p" => Length.profile (len C)
local notation "l" => len C

variable {x y : Sb X} {s t h : ℝ}

omit [LocalCore C] in
lemma h_dunk (hs : 0 ≤ s) (x : Sb X) (u : ℝ) (hu : 0 ≤ u) :
    (l).h (dunk s x).obj u = (l).h x.obj (s+u) - (l).h x.obj s := by
  rw [h_cost, h_cost, h_cost, ← dunk, dunk_add hu hs]
  simp only [dunk]
  ring

lemma rate_dunk (hs : 0 ≤ s) (x : Sb X) :
    rate (dunk s x) = p x.obj s := by
  rw [rate, (l).profile_translate hs (h_dunk hs x) le_rfl, add_zero]

omit [LocalCore C] in
lemma h_gap (x : Sb X) (t) : (l).h x.obj t = gap x (dunk t x) := by
  rw [gap, inf_eq_right.mpr (dunk_le ..), h_cost]
  rfl

omit [LocalCore C] in
lemma h_clip (le : y ≤ x) (t) :
    (l).h (y.proj.push x).obj t = (l).h x.obj t - gap y (dunk t x) := by
  rw [h_gap, dunk, ← Mor.seq_push, ← tau_nat, Mor.seq_push, Mor.gap_gc,
    Mor.pull_push, Sb.ker_proj, ← dunk, h_gap,
    gap, inf_eq_right.mpr (sup_le (dunk_le ..) le), gap,
    inf_eq_right.mpr (dunk_le ..), gap_eq, sup_comm]
  ring

lemma crop_end (hs : 0 ≤ s) (sh : s ≤ h) (y : Sb X) :
    p y.obj h * s ≤ gap (crop h y) (K (h-s) X) := by
  have u := (l).profile_mul_le_diff y.obj (sub_nonneg.mpr sh) (sub_le_self _ hs)
  rw [gap, crop, inf_assoc, inf_eq_right.mpr (K_mono (sub_le_self _ hs) _), ← crop, ← crop,
    crop_rk, crop_rk]
  rw [sub_sub_cancel, h_cost, h_cost] at u
  exact u

lemma postCrop_cost (hh : 0 < h) (le : y ≤ x) :
    rate ((crop h y).proj.push (crop h x)) ≤ rate x - p y.obj h := by
  apply (l).profile_le le_rfl
  intro u hu
  let s := min h u
  have hs : 0 < s := lt_min hh hu
  have sh : s ≤ h := min_le_left ..
  refine ((l).sec_anti_right _ le_rfl hs (min_le_right ..)).trans ?_
  rw [Length.sec, sub_zero, (l).h_zero, sub_zero, div_le_iff₀ hs,
    h_clip (crop_mono h le), sub_mul]
  apply sub_le_sub
  · simpa only [(l).h_zero, sub_zero] using
      ((l).diff_le_profile_mul (crop h x).obj hs.le).trans (mul_le_mul_of_nonneg_right
        (rate_le (crop_le h x)) (sub_nonneg.mpr hs.le))
  · refine (crop_end hs.le sh y).trans (gap_anti_right ?_ _)
    rw [← killed_cut_iff]
    apply killed_cut_tau (sub_nonneg.mpr sh) hs.le
    simpa using crop_killed h x

/-- Mean rate just beyond a shift. -/
def flicker (x : Sb X) (h t : ℝ) := rk (crop h (dunk t x))/h

omit [LocalCore C] in
lemma flicker_sec (hh : 0 ≤ h) (ht : 0 ≤ t) (x : Sb X) :
    flicker x h t = (l).sec x.obj t (t+h) := by
  rw [flicker, crop_rk, dunk_add hh ht, Length.sec, h_cost, h_cost]
  simp only [dunk, add_sub_cancel_left]
  ring

omit [LocalCore C] in
lemma flicker_nonneg (hh : 0 ≤ h) (x : Sb X) (t) :
    0 ≤ flicker x h t := div_nonneg ((l).sb_nonneg _) hh

omit [LocalCore C] in
lemma flicker_mono (hh : 0 ≤ h) (le : y ≤ x) (t) :
    flicker y h t ≤ flicker x h t :=
  div_le_div_of_nonneg_right (Ranked.rk_strictMono.monotone
    (crop_mono _ (dunk_mono _ le))) hh

lemma flicker_le (hh : 0 < h) (ht : 0 ≤ t) (x : Sb X) :
    flicker x h t ≤ rate x :=
  (flicker_sec hh.le ht x).le.trans
    (((l).sec_le_profile _ ht (lt_add_of_pos_right _ hh)).trans ((l).profile_anti _ ht))

omit [LocalCore C] [Measured C] in
lemma dunk_anti (hs : 0 ≤ s) (st : s ≤ t) (x : Sb X) : dunk t x ≤ dunk s x := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le st
  rw [← dunk_add hu hs]
  exact dunk_le ..

omit [LocalCore C] in
lemma flicker_anti (hh : 0 ≤ h) (hs : 0 ≤ s) (st : s ≤ t) (x : Sb X) :
    flicker x h t ≤ flicker x h s :=
  div_le_div_of_nonneg_right (Ranked.rk_strictMono.monotone
    (crop_mono _ (dunk_anti hs st x))) hh

lemma flicker_rate (hh : 0 < h) (hs : 0 ≤ s) (x : Sb X) :
    rate (crop h (dunk (s+h) x)) ≤ flicker x h s := by
  apply (rate_le (crop_le ..)).trans
  rw [rate_dunk (add_nonneg hs hh.le), flicker_sec hh.le hs]
  exact (l).profile_le_sec _ hs (lt_add_of_pos_right _ hh)

lemma flicker_cost (hh : 0 < h) (hs : 0 ≤ s) (le : y ≤ x) :
    rate ((crop h (dunk (s+h) y)).proj.push (crop h (dunk (s+h) x))) ≤
      flicker x h s - flicker y h (s+h+h) := by
  have hs' := add_nonneg hs hh.le
  refine (postCrop_cost hh (dunk_mono _ le)).trans ?_
  rw [rate_dunk hs', (l).profile_translate hs' (h_dunk hs' y) hh.le,
    flicker_sec hh.le hs, flicker_sec hh.le (add_nonneg hs' hh.le)]
  exact sub_le_sub ((l).profile_le_sec _ hs (lt_add_of_pos_right _ hh))
    ((l).sec_le_profile _ (add_nonneg hs' hh.le) (lt_add_of_pos_right _ hh))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
