module

public import OAI.NumberTheory.Langlands.Length.H

import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Secants of prefix length

Concavity from the inequality on increments (balanced case), and
prefix profile bounds. No continuity assumption needed for concavity:
if there were a positive defect against a chord, midpoint reflection
off an endpoint would double it, contradicting boundedness by iteration.

Profile inequalities assume bounded prefix growth (`DepthBounded`).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open Depths

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)
variable {X : C} {a b s t : ℝ}

/-- Secant of prefix length. -/
@[expose]
def sec (X : C) (s t : ℝ) : ℝ :=
  (ℓ.h X t - ℓ.h X s) / (t - s)

theorem sec_mul (X : C) (s t : ℝ) :
    ℓ.sec X s t * (t - s) = ℓ.h X t - ℓ.h X s := by
  by_cases h : t = s
  · rw [h, sub_self, mul_zero, sub_self]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem sec_nonneg (X : C) (hst : s ≤ t) : 0 ≤ ℓ.sec X s t :=
  div_nonneg (sub_nonneg.mpr (ℓ.h_mono X hst)) (sub_nonneg.mpr hst)

section

variable [ℓ.Balanced]

theorem h_mid (X : C) (ha : 0 ≤ a) (h : a ≤ s) (he : a + b = s + s) :
    ℓ.h X a + ℓ.h X b ≤ ℓ.h X s + ℓ.h X s := by
  have hsa : 0 ≤ s - a := sub_nonneg.mpr h
  let u := b - a
  have hu : s - a ≤ u := by dsimp [u]; linarith
  have hm := ℓ.diff_h_le (D a X).obj hsa hu
  rw [show u - (s - a) = s - a by dsimp [u]; linarith,
      h_D ℓ X ha (hsa.trans hu), h_D ℓ X ha hsa,
      show a + u = b by dsimp [u]; ring, add_sub_cancel] at hm
  linarith

theorem h_chord (X : C) (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) :
    ℓ.h X a + ℓ.sec X a b * (s - a) ≤ ℓ.h X s := by
  let v := ℓ.sec X a b
  have slope : v * (b - a) = ℓ.h X b - ℓ.h X a := ℓ.sec_mul ..
  let f := fun t => ℓ.h X a + v * (t - a) - ℓ.h X t
  have fa : f a = 0 := by simp [f]
  have fb : f b = 0 := by simp only [f, slope]; ring
  let R := sSup (f '' Set.Icc a b)
  have hb : BddAbove (f '' Set.Icc a b) := by
    refine ⟨ℓ.h X b, ?_⟩
    rintro _ ⟨t, ⟨_, ht⟩, rfl⟩
    have hv : 0 ≤ v := ℓ.sec_nonneg X (has.trans hsb)
    dsimp only [f]
    linarith only [slope, ℓ.h_nonneg X t, mul_le_mul_of_nonneg_left (sub_le_sub_left ht a) hv]
  have leR t h₁ h₂ : f t ≤ R := le_csSup hb ⟨t, ⟨h₁, h₂⟩, rfl⟩
  have mid {x y t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) (e : x + y = t + t) :
      f t + f t ≤ f x + f y := by
    dsimp only [f]
    linarith only [ℓ.h_mid X hx h e, congrArg (v * ·) e]
  have hhalf : R ≤ R / 2 := by
    refine csSup_le ⟨_, s, ⟨has, hsb⟩, rfl⟩ ?_
    rintro _ ⟨t, ⟨hat, htb⟩, rfl⟩
    rcases le_total (t + t) (a + b) with h|h
    · let y := t + t - a
      have m := mid ha hat (add_sub_cancel a (t + t))
      have l := leR y (by dsimp [y]; linarith) (by dsimp [y]; linarith)
      linarith only [fa, m, l]
    · let x := t + t - b
      have ax : a ≤ x := by dsimp [x]; linarith
      have xt : x ≤ t := by dsimp [x]; linarith
      linarith only [fb, leR x ax (xt.trans htb), mid (ha.trans ax) xt (sub_add_cancel _ b)]
  exact sub_nonpos.mp ((leR s has hsb).trans (by linarith only [hhalf]))

theorem sec_anti_right (X : C) (ha : 0 ≤ a) (has : a < s) (hsb : s ≤ b) :
    ℓ.sec X a b ≤ ℓ.sec X a s := by
  change _ ≤ _ / _
  rw [le_div_iff₀ (sub_pos.mpr has)]
  linarith only [ℓ.h_chord X ha has.le hsb]

theorem sec_anti_left (X : C) (ha : 0 ≤ a) (has : a ≤ s) (hsb : s < b) :
    ℓ.sec X s b ≤ ℓ.sec X a b := by
  change _ / _ ≤ _
  rw [div_le_iff₀ (sub_pos.mpr hsb)]
  linarith only [ℓ.h_chord X ha has hsb.le, ℓ.sec_mul X a b]

theorem sec_anti (X : C) (ha : 0 ≤ a) (hab : a < b) (hst : s < t)
    (has : a ≤ s) (hbt : b ≤ t) : ℓ.sec X s t ≤ ℓ.sec X a b :=
  (ℓ.sec_anti_left X ha has hst).trans (ℓ.sec_anti_right X ha hab hbt)

end

@[simp] theorem profile_clamp (X : C) (t : ℝ) :
    ℓ.profile X (max t 0) = ℓ.profile X t := by
  unfold profile
  rw [max_eq_left (le_max_right t 0)]

theorem profile_nonpos_arg (X : C) (ht : t ≤ 0) : ℓ.profile X t = ℓ.profile X 0 := by
  rw [← profile_clamp, max_eq_right ht]

theorem profile_eq (X : C) (hs : 0 ≤ s) :
    ℓ.profile X s = ⨆ t : Set.Ioi s, ℓ.sec X s t := by
  unfold profile
  rw [max_eq_left hs]
  rfl

theorem profile_le (hs : 0 ≤ s) {c : ℝ} (h : ∀ t > s, ℓ.sec X s t ≤ c) :
    ℓ.profile X s ≤ c := by
  rw [ℓ.profile_eq X hs]
  exact ciSup_le (fun t => h t t.prop)

theorem exists_sec_gt (hs : 0 ≤ s) {c : ℝ} (h : c < ℓ.profile X s) :
    ∃ t > s, c < ℓ.sec X s t := by
  by_contra! e
  exact (ℓ.profile_le hs e).not_gt h

variable [ℓ.DepthBounded]

theorem sec_le_profile (X : C) (hs : 0 ≤ s) (hst : s < t) :
    ℓ.sec X s t ≤ ℓ.profile X s := by
  obtain ⟨r, hr⟩ := DepthBounded.bound (ℓ := ℓ) X
  rw [ℓ.profile_eq X hs]
  refine le_ciSup (f := fun u : Set.Ioi s => ℓ.sec X s u) ?_ (⟨t, hst⟩ : Set.Ioi s)
  use r
  rintro _ ⟨⟨u, hus : s < u⟩, rfl⟩
  apply (div_le_iff₀ (sub_pos.mpr hus)).mpr
  refine (ℓ.diff_h_le X hs hus.le).trans ?_
  simpa only [max_eq_left (sub_pos.mpr hus).le, mul_comm (u - s)] using hr (u - s)

theorem profile_le_sec (X : C) (hs : 0 ≤ s) (hst : s < t) :
    ℓ.profile X t ≤ ℓ.sec X s t :=
  ℓ.profile_le (hs.trans hst.le) (fun _ h => ℓ.sec_anti X hs hst h hst.le h.le)

theorem profile_nonneg (X : C) (s : ℝ) : 0 ≤ ℓ.profile X s := by
  rw [← profile_clamp]
  obtain ⟨t, ht⟩ := exists_gt (max s 0)
  exact (ℓ.sec_nonneg X ht.le).trans (ℓ.sec_le_profile X (le_max_right ..) ht)

theorem profile_anti (X : C) : Antitone (ℓ.profile X) := by
  intro s t h
  rw [← ℓ.profile_clamp X s, ← ℓ.profile_clamp X t]
  have h' : max s 0 ≤ max t 0 := max_le_max h le_rfl
  rcases h'.eq_or_lt with h|h
  · rw [h]
  · exact (ℓ.profile_le_sec X (le_max_right ..) h).trans
      (ℓ.sec_le_profile X (le_max_right ..) h)

theorem profile_le_initial (X : C) (s : ℝ) : ℓ.profile X s ≤ ℓ.profile X 0 := by
  rw [← profile_clamp]
  exact ℓ.profile_anti X (le_max_right ..)

theorem profile_mul_le_diff (X : C) (hs : 0 ≤ s) (hst : s ≤ t) :
    ℓ.profile X t * (t - s) ≤ ℓ.h X t - ℓ.h X s := by
  rcases hst.eq_or_lt with rfl|h
  · simp
  · exact (le_div_iff₀ (sub_pos.mpr h)).mp (ℓ.profile_le_sec X hs h)

theorem diff_le_profile_mul (X : C) (hst : s ≤ t) :
    ℓ.h X t - ℓ.h X s ≤ ℓ.profile X s * (t - s) := by
  rcases hst.eq_or_lt with rfl|h
  · simp
  rcases le_total t 0 with ht|ht
  · rw [h_nonpos ℓ ht, h_nonpos ℓ (hst.trans ht), sub_zero]
    exact mul_nonneg (ℓ.profile_nonneg ..) (sub_nonneg.mpr hst)
  have hl : max s 0 ≤ t := max_le hst ht
  rw [← ℓ.profile_clamp X s, ← ℓ.h_clamp X s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show t - max s 0 ≤ t - s by
    linarith only [le_max_left s (0 : ℝ)]) (ℓ.profile_nonneg ..))
  rcases hl.eq_or_lt with rfl|hlt
  · simp
  · exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (ℓ.sec_le_profile X (le_max_right ..) hlt)

theorem profile_mul_le_h (X : C) (ht : 0 ≤ t) :
    ℓ.profile X t * t ≤ ℓ.h X t := by
  simpa only [h_zero, sub_zero] using ℓ.profile_mul_le_diff X le_rfl ht

theorem h_le_profile_mul (X : C) (t : ℝ) :
    ℓ.h X t ≤ ℓ.profile X 0 * max t 0 := by
  simpa only [h_zero, h_clamp, sub_zero] using ℓ.diff_le_profile_mul X (le_max_right t 0)

theorem profile_mul_le (X : C) (ht : 0 ≤ t) : ℓ.profile X t * t ≤ ℓ X :=
  (ℓ.profile_mul_le_h X ht).trans (ℓ.h_le X t)

theorem abs_diff_h_le (X : C) (s t : ℝ) :
    |ℓ.h X s - ℓ.h X t| ≤ ℓ.profile X 0 * |s - t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this t s (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (ℓ.h_mono X h))]
  exact (ℓ.diff_le_profile_mul X h).trans
    (mul_le_mul_of_nonneg_right (ℓ.profile_le_initial ..) (sub_nonneg.mpr h))

end OAI.NumberTheory.Langlands.Length
