module

public import OAI.NumberTheory.Langlands.Length.Profile

import Mathlib.Tactic.Linarith

/-!
# Comparison by profiles

Recovering the prefix lengths and lengths from profile equality, and
comparison by inequalities. Elementary argument (keeping this import
independent of the analysis library on derivatives and integrals).
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths
open scoped Ac

/-- Telescoping comparison along a mesh. -/
private theorem mesh_aux (f p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → f y - f x ≤ (y - x) * (p x - p y)) :
    f b ≤ f a := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((b - a) * (p a - p b) / (f b - f a)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hc)] at hn
  let d := (b - a) / n
  have hd : 0 < d := div_pos (sub_pos.mpr hlt) hn.1
  let x (k : ℕ) := a + k * d
  have base : x 0 = a := by simp [x]
  have top : x n = b := by dsimp [x, d]; rw [mul_div_cancel₀ _ hn.1.ne', add_sub_cancel]
  have step (k : ℕ) : x (k + 1) - x k = d := by dsimp [x]; push_cast; ring
  have mono : StrictMono x := strictMono_nat_of_lt_succ
    (fun k => sub_pos.mp ((step k).symm ▸ hd))
  have bound (k : ℕ) (hk : k ≤ n) : f (x k) - f a ≤ d * (p a - p (x k)) := by
    induction k with
    | zero => simp [base]
    | succ k ih =>
      have e := h (x k) (x (k + 1)) (base ▸ mono.monotone k.zero_le)
        (mono (Nat.lt_succ_self k)) (top ▸ mono.monotone hk)
      rw [step] at e
      linarith only [e, ih (Nat.le_of_succ_le hk)]
  have e := bound n le_rfl
  unfold d at e
  rw [top, div_mul_eq_mul_div, le_div_iff₀ hn.1, mul_comm] at e
  exact hn.2.not_ge e

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.DepthBounded]
variable {X Y : C} {a b d : ℝ}

theorem diff_h_le_of_profile_le (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → ℓ.profile X x ≤ ℓ.profile Y x) :
    ℓ.h X b - ℓ.h X a ≤ ℓ.h Y b - ℓ.h Y a := by
  suffices ℓ.h X b - ℓ.h Y b ≤ ℓ.h X a - ℓ.h Y a by linarith only [this]
  refine mesh_aux (fun t => ℓ.h X t - ℓ.h Y t) (ℓ.profile Y) hab ?_
  intro x y hx hxy hy
  have hm := mul_le_mul_of_nonneg_right (h x hx (hxy.trans_le hy))
    (sub_nonneg.mpr hxy.le)
  linarith only [hm, ℓ.diff_le_profile_mul X hxy.le,
    ℓ.profile_mul_le_diff Y (ha.trans hx) hxy.le]

theorem h_le_of_profile_le
    (h : ∀ x, 0 ≤ x → x < b → ℓ.profile X x ≤ ℓ.profile Y x) :
    ℓ.h X b ≤ ℓ.h Y b := by
  rcases le_total b 0 with hb|hb
  · rw [ℓ.h_nonpos hb, ℓ.h_nonpos hb]
  · simpa only [h_zero, sub_zero] using ℓ.diff_h_le_of_profile_le le_rfl hb h

theorem le_of_profile_le (kx : Killed d X)
    (h : ∀ x, 0 ≤ x → x < d → ℓ.profile X x ≤ ℓ.profile Y x) :
    ℓ X ≤ ℓ Y := by
  rw [← ℓ.h_killed kx]
  exact (ℓ.h_le_of_profile_le h).trans (ℓ.h_le ..)

theorem h_eq_of_profile_eq
    (h : ∀ x, 0 ≤ x → x < b → ℓ.profile X x = ℓ.profile Y x) :
    ℓ.h X b = ℓ.h Y b :=
  le_antisymm (ℓ.h_le_of_profile_le fun x hx hb => (h x hx hb).le)
    (ℓ.h_le_of_profile_le fun x hx hb => (h x hx hb).ge)

theorem eq_of_profile_eq (kx : Killed d X) (ky : Killed d Y)
    (h : ∀ x, 0 ≤ x → x < d → ℓ.profile X x = ℓ.profile Y x) :
    ℓ X = ℓ Y := by
  rw [← ℓ.h_killed kx, ← ℓ.h_killed ky]
  exact ℓ.h_eq_of_profile_eq h

theorem mul_le_diff_h {r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → r ≤ ℓ.profile X x) :
    r * (b - a) ≤ ℓ.h X b - ℓ.h X a := by
  suffices r * b - ℓ.h X b ≤ r * a - ℓ.h X a by linarith only [this]
  refine mesh_aux (fun t => r * t - ℓ.h X t) (ℓ.profile X) hab ?_
  intro x y hx hxy hy
  have hm := mul_le_mul_of_nonneg_right (h x hx (hxy.trans_le hy))
    (sub_nonneg.mpr hxy.le)
  linarith only [hm, ℓ.profile_mul_le_diff X (ha.trans hx) hxy.le]

theorem mul_le_h {r : ℝ}
    (h : ∀ x, 0 ≤ x → x < b → r ≤ ℓ.profile X x) :
    max b 0 * r ≤ ℓ.h X b := by
  rcases le_total b 0 with hb|hb
  · rw [ℓ.h_nonpos hb, max_eq_right hb, zero_mul]
  · rw [mul_comm, max_eq_left hb]
    simpa only [h_zero, sub_zero] using ℓ.mul_le_diff_h le_rfl hb h

theorem flat_iff_profile (hx : Killed d X) :
    ℓ.Flat d X ↔ ∀ t, 0 ≤ t → t < d → ℓ.profile X t = ℓ.profile X 0 := by
  refine ⟨fun hf t ht h => ?_, fun h => ?_⟩
  · rw [hf.profile_eq t, ite_eq_left (by rwa [max_eq_left ht])]
  · refine ⟨hx, ℓ.profile X 0, fun t => ?_⟩
    have he : ℓ.h X (min t d) = ℓ.h X t := by
      rcases le_total t d with ht|ht
      · rw [min_eq_left ht]
      · rw [min_eq_right ht, ℓ.h_killed hx, ℓ.h_killed (hx.mono ht)]
    rw [← he]
    apply le_antisymm
    · rw [mul_comm]
      exact ℓ.h_le_profile_mul ..
    · exact ℓ.mul_le_h (fun x hx hx' => (h x hx
        (hx'.trans_le (min_le_right ..))).ge)

end OAI.NumberTheory.Langlands.Length
