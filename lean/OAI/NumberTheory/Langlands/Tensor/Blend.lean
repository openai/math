module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import Mathlib.Algebra.Module.Defs

/-!
# Straight family between two sheets

The sheets result from a common sheet varying only placements and scores by
straight interpolation. One builds such relations through products and
zipping; convexity then applies directly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y Z A B C α : Type} [AddCommMonoid X] [Module ℝ X]

def SFormat.mix (s t : SFormat Y α) (h : s.fmt = t.fmt) (a b : ℝ) : SFormat Y α :=
  ⟨s.fmt, fun i => a * s.score i + b * t.score i,
    (s.valid.mul a).add (h ▸ t.valid.mul b)⟩

@[simp] theorem SFormat.mix_fmt (s t : SFormat Y α) h a b :
    (s.mix t h a b).fmt = s.fmt := rfl
@[simp] theorem SFormat.mix_score (s t : SFormat Y α) h a b i :
    (s.mix t h a b).score i = a * s.score i + b * t.score i := rfl

namespace Sheet

/-- Placement and score blend; no requirement on `a`, `b` here. -/
inductive Blend (a b : ℝ) : Sheet X A → Sheet X A → Sheet X A → Prop where
  | mk {α Y : Type} [Countable α] (s t : SFormat Y α) (h : s.fmt = t.fmt)
      (x y : Y → X) (v : α → A) :
    Blend a b (mk (s.map x) v) (mk (t.map y) v)
      (mk ((s.mix t h a b).map fun i => a • x i + b • y i) v)

end Sheet
end OAI.NumberTheory.Langlands.Tensor
