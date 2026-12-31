module

public import OAI.NumberTheory.Langlands.GradeSys.Patch
public import OAI.NumberTheory.Langlands.GradingBasic
import Mathlib.Tactic.LinearCombination

/-!
# Markers independent of plain cuts

Special case of `Patch`: each slot rectangular and its cut has exact
rank-independent intersection with every passive cut.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

variable {X S : GradeSys}

/-- A pad independent of all plain cuts. -/
structure Pad (H : X.Hom S) where
  slot (w : PosReal) : S.win w
  rect : S.Rect slot
  ratio : ℝ
  ratio_nonneg : 0 ≤ ratio
  mix (w : PosReal) (x : X.win w) : rk (slot w ⊓ H.copy w x) = ratio * rk x

theorem Hom.copy_prefix_eq (H : X.Hom S) (w : PosReal) (t : ℝ) :
    H.copy w (X.pref w t) = S.pref w t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [X.pref_of_nonpos ht, S.pref_of_nonpos ht, map_bot]
  rcases le_total (w : ℝ) t with ht' | ht'
  · rw [X.pref_of_ge ht', S.pref_of_ge ht', map_top]
  let v : PosReal := ⟨t, ht⟩
  have h := Fits.start (v:=v) ht'
  have len := X.len_pref ht.le ht'
  have top := S.len_pref ht.le ht'
  have mass : S.mass = X.mass := by
    simpa only [H.scale, one_mul, map_top, rk_top] using (H.copy w).rk_apply ⊤
  have meet : t * S.mass = w * rk (H.copy w (X.pref w t) ⊓ S.pref w t) := by
    simpa only [H.layer_copy h, X.layer_pref h, sub_zero, X.pref_full v,
      map_top, rk_top, cum] using S.len_layer_start (v:=v) ht' (H.copy w (X.pref w v))
  apply le_antisymm
  · rw [← inf_eq_left]
    refine eq_of_le_of_rk_ge inf_le_left (le_of_eq (mul_left_cancel₀ w.property.ne' ?_))
    rw [← meet, mass, RankHom.rk_apply, H.scale, one_mul, len]
  · rw [← inf_eq_right]
    refine eq_of_le_of_rk_ge inf_le_right (le_of_eq (mul_left_cancel₀ w.property.ne' ?_))
    rw [← meet, top]

namespace Pad

variable {H : X.Hom S} (P : Pad H)

/-- Copy on this pad. -/
def cap (w : PosReal) (x : X.win w) : S.win w := P.slot w ⊓ H.copy w x

variable {w v : PosReal} {a : ℝ} (x y : X.win w)

@[simp] theorem cap_top (w : PosReal) : P.cap w ⊤ = P.slot w := by simp [cap]

@[simp] theorem cap_inf : P.cap w (x ⊓ y) = P.cap w x ⊓ P.cap w y := by
  unfold cap; rw [map_inf]; ac_rfl

theorem cap_mono (w : PosReal) : Monotone (P.cap w) :=
  fun _ _ h => inf_le_inf le_rfl ((H.copy w).monotone h)

@[simp] theorem rk_cap : rk (P.cap w x) = P.ratio * rk x := P.mix w x

@[simp] theorem gap_cap : gap (P.cap w x) (P.cap w y) = P.ratio * gap x y := by
  rw [gap, ← cap_inf, rk_cap, rk_cap, ← mul_sub, gap]

@[simp] theorem cap_sup : P.cap w (x ⊔ y) = P.cap w x ⊔ P.cap w y := by
  refine (eq_of_le_of_rk_ge (sup_le (P.cap_mono w le_sup_left) (P.cap_mono w le_sup_right)) ?_).symm
  have h := rk_sup_add_rk_inf (P.cap w x) (P.cap w y)
  rw [← cap_inf, P.rk_cap, P.rk_cap, P.rk_cap] at h
  rw [P.rk_cap]
  apply le_of_eq
  linear_combination P.ratio * rk_sup_add_rk_inf x y - h

theorem cum_cap (t : ℝ) : S.cum (P.cap w x) t = P.ratio * X.cum x t := by
  unfold cum cap
  rw [← H.copy_prefix_eq, inf_assoc, ← map_inf, P.mix]; ac_rfl

theorem layer_cap (h : Fits w a v) : S.layer a v (P.cap w x) = P.cap v (X.layer a v x) := by
  apply eq_of_le_of_rk_ge
  · unfold cap; rw [← H.layer_copy h, ← P.rect h]
    exact le_inf (S.layer_mono h inf_le_left) (S.layer_mono h inf_le_right)
  · refine le_of_eq (mul_left_cancel₀ v.property.ne' ?_)
    rw [S.len_layer_eq h, cum_cap, cum_cap, ←mul_sub, ← X.len_layer_eq h, rk_cap]
    ac_rfl

/-- Assembly from pads gives patching data. -/
def patch {B : Shares} (p : B → Pad H) (h : ∀ g, (p g).ratio ≤ B.wt g) : Patch H B where
  mark g := (p g).cap
  le_copy _ _ _ := inf_le_right
  mark_sup g _ := (p g).cap_sup
  gap_le g w x y := by
    rw [gap_cap]; exact mul_le_mul_of_nonneg_right (h g) (gap_nonneg ..)
  le_layer_mark g _ _ _ h x := ((p g).layer_cap x h).ge

end Pad

end OAI.NumberTheory.Langlands.GradeSys
