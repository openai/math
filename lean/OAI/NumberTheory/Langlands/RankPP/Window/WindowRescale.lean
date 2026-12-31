module

public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.RankPP.RankRescale
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.CutsGap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP.Window

variable {C : Ac} {S : RankPP C ℝ} (W : S.Window)

/-- Window with all lengths multiplied by r. -/
def rescale (r : ℝ) (hr : 0 < r) : S.Window where
  dst := W.dst.rescale r hr
  sp p := W.dst.rescaleQuot r hr (W.sp p)
  sp_bot := by simp
  sp_top := by simp
  inc := by
    intro X Y f p q h
    rw [← RawPP.Hom.app_map]
    exact (W.dst.rescaleQuot r hr).mono (W.inc f h)
  scale := r * W.scale
  nonneg := mul_nonneg hr.le W.nonneg
  len p := by simp [W.len, mul_assoc]

variable (r : ℝ) (hr : 0 < r) {X : C}

def rescaleMap : W.dst.Hom (W.rescale r hr).dst :=
  (W.dst.rescaleQuot r hr).toHom

@[simp] theorem len_rescaleMap (p : W.dst.pred X) :
    (W.rescale r hr).dst.len (W.rescaleMap r hr p) = r * W.dst.len p :=
  (W.dst.rescaleQuot r hr).len_app p

@[simp] theorem rescaleMap_le {p q : W.dst.pred X} :
    W.rescaleMap r hr p ≤ W.rescaleMap r hr q ↔ p ≤ q :=
  (W.dst.rescaleQuot r hr).le_iff.trans (W.dst.strict_rescale r hr).gap_eq_zero

theorem sp_rescale (p : S.pred X) :
    (W.rescale r hr).sp p = W.rescaleMap r hr (W.sp p) := rfl

@[simp] theorem sp_rescale_le (p q : S.pred X) :
    (W.rescale r hr).sp p ≤ (W.rescale r hr).sp q ↔ W.sp p ≤ W.sp q :=
  W.rescaleMap_le r hr

@[simp] theorem scale_rescale : (W.rescale r hr).scale = r * W.scale := rfl

@[simp] theorem gap_rescale (p q : S.pred X) :
    (W.rescale r hr).gap p q = r * W.gap p q := by
  unfold gap RawPP.Length.gap
  rw [sp_rescale, sp_rescale, ← RawPP.Hom.app_inf, len_rescaleMap, len_rescaleMap, mul_sub]

@[simp] theorem bonus_rescale (p q : S.pred X) :
    (W.rescale r hr).bonus p q = r * W.bonus p q := by
  unfold bonus
  rw [sp_rescale, sp_rescale, sp_rescale, ← RawPP.Hom.app_inf,
    len_rescaleMap, len_rescaleMap, mul_sub]

theorem Depth.rescale {U V W : S.Window} (h : U.Depth V W) :
    (U.rescale r hr).Depth (V.rescale r hr) (W.rescale r hr) := by
  intro X p q x
  simpa [← mul_add] using mul_le_mul_of_nonneg_left (h p q x) hr.le

end OAI.NumberTheory.Langlands.RankPP.Window
