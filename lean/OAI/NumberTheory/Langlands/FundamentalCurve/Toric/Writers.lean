module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Font.FontInk
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawInkPen

/-!
# Writers on valid bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

theorem writers [HaveSun] [HaveFinite] [EN.ReadingComparisonResults]
    (B : Base) [B.Valid] [Coherent B.R] [NeutralTensor B.R] : Writers B.R := by
  intro w h
  obtain ⟨N, G, hG, hN⟩ := HaveFinite.exists_glift B
  let := hG.toSound.blue
  have rate : EN.HasRate N.gen 1 := by intro A; rw [one_mul]; exact hN _
  let r := Font.rawInk G ⟨w,h⟩ rate
  exact ⟨_, _, r.finish_good, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
