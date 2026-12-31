module

public import OAI.NumberTheory.Langlands.RawPP.Height

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S : RawPP C} (h : S.Height)

/-- Rescaled height (zero for nonpositive r). -/
def rescale (r : ℝ) : S.Height where
  val p := ENNReal.ofReal r * h p
  bot := by simp
  top := by simp
  graph := by simp
  add := by simp [mul_add]
  submod p q := by rw [← mul_add, ← mul_add]; exact mul_le_mul' le_rfl (h.submod p q)

@[simp] theorem rescale_val (r : ℝ) {X} (p : S.pred X) :
    h.rescale r p = ENNReal.ofReal r * h p := rfl

end OAI.NumberTheory.Langlands.RawPP.Height
