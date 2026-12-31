module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightRescale
import Mathlib.Basic.ENNReal.Inv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal

theorem RawPP.Height.Lsc.rescale {C : Ac} {S : RankPP C ℝ} {h : S.Height} (hl : h.Lsc)
    (r : ℝ) : (h.rescale r).Lsc := by
  intro a p c hc
  by_cases z : ENNReal.ofReal r = 0
  · simp [z] at hc
  have iff (q : S.pred a) :
      c / ENNReal.ofReal r < h q ↔ c < h.rescale r q := by
    rw [ENNReal.div_lt_iff (.inl z) (.inl ENNReal.ofReal_ne_top), rescale_val, mul_comm (h q)]
  exact (hl a p _ ((iff p).mpr hc)).mono fun q hq => (iff q).mp hq

namespace ArithmeticIntersections.Packet.Space.Gauge

variable {S : Space} (h : S.Gauge)

private theorem aux {a b x y z : ℝ≥0∞} (h : z ≤ a*x + b*y) (r : ℝ≥0∞) :
    r * z ≤ a * (r * x) + b * (r * y) := by
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  exact mul_le_mul' le_rfl h

def rescale (r : ℝ) : S.Gauge where
  toHeight := h.toHeight.rescale r
  lsc := h.lsc.rescale r
  val_smul := by simp
  rect_le p q hx := by exact aux (h.rect_le p q hx) _
  corect_le p q hx := by exact aux (h.corect_le p q hx) _

@[simp] theorem rescale_val (r : ℝ) {a} (p : S.pred a) :
    h.rescale r p = ENNReal.ofReal r * h p := rfl

end ArithmeticIntersections.Packet.Space.Gauge
end OAI.NumberTheory.Langlands
