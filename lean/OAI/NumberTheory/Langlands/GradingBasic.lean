module

public import OAI.NumberTheory.Langlands.GradingDefs
import Mathlib.Tactic.Linarith

/-!
# Grades within a window

Basic rules for a `GradeSys`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {w v : PosReal} {a : ℝ}

namespace Fits

theorem refl (w : PosReal) : Fits w 0 w := ⟨le_rfl, by rw [zero_add]⟩

theorem start (h : (v:ℝ) ≤ w) : Fits w 0 v :=
  ⟨le_rfl, by rwa [zero_add]⟩

theorem width_le (h : Fits w a v) : (v:ℝ) ≤ w :=
  (le_add_of_nonneg_left h.nonneg).trans h.end_le

theorem start_lt (h : Fits w a v) : a < w :=
  (lt_add_of_pos_right _ v.property).trans_le h.end_le

theorem end_pos (h : Fits w a v) : 0 < a + (v:ℝ) :=
  add_pos_of_nonneg_of_pos h.nonneg v.property

theorem comp (h : Fits w a v) {b : ℝ} {u : PosReal} (h' : Fits v b u) :
    Fits w (a + b) u :=
  ⟨add_nonneg h.nonneg h'.nonneg, by
    rw [add_assoc]; exact (add_le_add le_rfl h'.end_le).trans h.end_le⟩

end Fits

namespace GradeSys

variable (S : GradeSys)

/-- Length accumulated up to depth `t`, i.e., unnormalized. -/
def cum (x : S.win w) (t : ℝ) : ℝ := w * rk (x ⊓ S.pref w t)

@[simp] theorem cum_zero (x : S.win w) : S.cum x 0 = 0 := by
  simp [cum]

@[simp] theorem cum_full (x : S.win w) : S.cum x w = w * rk x := by
  simp [cum]

theorem len_layer_eq (h : Fits w a v) (x : S.win w) :
    v.val * rk (S.layer a v x) = S.cum x (a + v) - S.cum x a := by
  rw [S.len_layer h, mul_sub, cum, cum]

theorem len_layer_start (h : v.val ≤ w) (x : S.win w) :
    v.val * rk (S.layer 0 v x) = S.cum x v := by
  rw [S.len_layer_eq (Fits.start h), cum_zero, sub_zero, zero_add]

theorem cum_layer (h : Fits w a v) (x : S.win w)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ v) :
    S.cum (S.layer a v x) t = S.cum x (a + t) - S.cum x a := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let u : PosReal := ⟨t, ht⟩
  change S.cum _ u = _
  rw [← S.len_layer_start ht', S.layer_layer h (Fits.start ht'),
    S.len_layer_eq (h.comp (Fits.start ht')), add_zero]

theorem pref_of_nonpos {t : ℝ} (ht : t ≤ 0) : S.pref w t = ⊥ :=
  bot_unique ((S.pref_mono w ht).trans (S.pref_zero w).le)

theorem pref_of_ge {t : ℝ} (ht : w.val ≤ t) : S.pref w t = ⊤ :=
  top_unique ((S.pref_full w).ge.trans (S.pref_mono w ht))

theorem len_pref {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ w) :
    w.val * rk (S.pref w t) = t * S.mass := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  simpa [S.layer_top (Fits.start (v := ⟨t, ht⟩) ht'), S.rk_top, cum] using
    (S.len_layer_start (v := ⟨t, ht⟩) ht' ⊤).symm

theorem layer_cum_clamped (h : Fits w a v) (x : S.win w) (t : ℝ) :
    S.cum (S.layer a v x) (t - a) =
      S.cum x (min t (a + v)) - S.cum x (min t a) := by
  rcases le_total t a with h' | h'
  · simp [cum, S.pref_of_nonpos (sub_nonpos.mpr h'), min_eq_left h',
      min_eq_left (h'.trans (le_add_of_nonneg_right v.property.le))]
  rw [min_eq_right h']
  rcases le_total t (a + v) with h'' | h''
  · rw [S.cum_layer h x (sub_nonneg.mpr h') (by linarith), min_eq_left h'',
      add_sub_cancel]
  rw [min_eq_right h'', cum, S.pref_of_ge (by linarith), inf_top_eq, S.len_layer_eq h]

theorem cum_inf_pref (x : S.win w) (t s : ℝ) :
    S.cum (x ⊓ S.pref w t) s = S.cum x (min t s) := by
  rw [cum, cum, inf_assoc]
  rcases le_total t s with h|h
  · rw [min_eq_left h, inf_eq_left.mpr (S.pref_mono w h)]
  · rw [min_eq_right h, inf_eq_right.mpr (S.pref_mono w h)]

theorem rk_layer_inf_pref (h : Fits w a v) (x : S.win w) (t : ℝ) :
    rk (S.layer a v (x ⊓ S.pref w t)) =
      rk (S.layer a v x ⊓ S.pref v (t - a)) := by
  apply mul_left_cancel₀ v.property.ne'
  rw [S.len_layer_eq h, cum_inf_pref, cum_inf_pref]
  exact (S.layer_cum_clamped h x t).symm

theorem layer_le_pref (h : Fits w a v) {x : S.win w} {t : ℝ}
    (hx : x ≤ S.pref w t) : S.layer a v x ≤ S.pref v (t - a) := by
  have H := S.rk_layer_inf_pref h x t
  rw [inf_eq_left.mpr hx] at H
  exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left H.le)

theorem layer_inf_pref (h : Fits w a v) (x : S.win w) (t : ℝ) :
    S.layer a v (x ⊓ S.pref w t) = S.layer a v x ⊓ S.pref v (t - a) :=
  eq_of_le_of_rk_ge (le_inf (S.layer_mono h inf_le_left) (S.layer_le_pref h inf_le_right))
    (S.rk_layer_inf_pref h x t).ge

theorem layer_pref (h : Fits w a v) (t : ℝ) :
    S.layer a v (S.pref w t) = S.pref v (t - a) := by
  simpa [S.layer_top h] using S.layer_inf_pref h ⊤ t

theorem layer_bot (h : Fits w a v) : S.layer a v (⊥ : S.win w) = ⊥ := by
  rw [← S.pref_zero, S.layer_pref h, S.pref_of_nonpos (sub_nonpos.mpr h.nonneg)]

theorem cum_mono (x : S.win w) : Monotone (S.cum x) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (rk_mono (inf_le_inf le_rfl (S.pref_mono w h))) w.property.le

theorem cum_nonneg (x : S.win w) (t : ℝ) : 0 ≤ S.cum x t :=
  mul_nonneg w.property.le (rk_nonneg _)

theorem cum_le (x : S.win w) (t : ℝ) : S.cum x t ≤ w.val * rk x :=
  mul_le_mul_of_nonneg_left (rk_mono inf_le_left) w.property.le

theorem len_layer_sub_le (h : Fits w a v) {x y : S.win w} (hxy : x ≤ y) :
    v.val * (rk (S.layer a v y) - rk (S.layer a v x)) ≤
      w.val * (rk y - rk x) := by
  rw [mul_sub, S.len_layer h, S.len_layer h, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ w.property.le
  let p := S.pref w (a + v)
  have h₁ := rk_sup_add_rk_inf x p
  have h₂ := rk_sup_add_rk_inf y p
  have h₃ : rk (x ⊔ p) ≤ rk (y ⊔ p) := rk_mono (sup_le_sup hxy le_rfl)
  have h₄ : rk (x ⊓ S.pref w a) ≤ rk (y ⊓ S.pref w a) := rk_mono (inf_le_inf hxy le_rfl)
  dsimp [p] at h₁ h₂ h₃
  linarith

theorem gap_layer_le (h : Fits w a v) (x y : S.win w) :
    v.val * gap (S.layer a v x) (S.layer a v y) ≤ w.val * gap x y :=
  (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (rk_mono (le_inf (S.layer_mono h inf_le_left)
      (S.layer_mono h inf_le_right))) _) v.property.le).trans
    (S.len_layer_sub_le h inf_le_left)

theorem rdist_layer_le (h : Fits w a v) (x y : S.win w) :
    v.val * rdist (S.layer a v x) (S.layer a v y) ≤ w.val * rdist x y := by
  rw [rdist, rdist, mul_add, mul_add]
  exact add_le_add (S.gap_layer_le h x y) (S.gap_layer_le h y x)

theorem mass_nonneg : 0 ≤ S.mass := by
  rw [← S.rk_top 1]
  exact rk_nonneg _

end GradeSys

end OAI.NumberTheory.Langlands
