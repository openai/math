module

public import OAI.NumberTheory.Langlands.Transverse.Simultaneous
public import OAI.NumberTheory.Langlands.Transverse.DummyLengths
import OAI.NumberTheory.Langlands.Transverse.DummyProj

/-!
# Deriving full simultaneous projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open MeasureTheory

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
  {A : Type} [MeasurableSpace A] [StandardBorelSpace A]

theorem Strong.simultaneous_label (h : Strong (len C)) (tails : Tails (len C))
    (μ : Measure A) [IsProbabilityMeasure μ] (X : C) :
    Nonempty (Simultaneous μ X) := by
  obtain ⟨Y, hy, m, cells⟩ := dummy_label tails (h.all_sizes _ (by norm_num)) μ X
  obtain ⟨W, hw, e, he⟩ := h.simultaneous hy
  exact ⟨⟨Y, W, hw, hy, m, @cells, e, fun hs => he.2 _ _ (m.cell_isCompl hs).symm⟩⟩

end OAI.NumberTheory.Langlands.Transverse
