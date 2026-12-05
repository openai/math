module

public import OAI.Yamabe.Sobolev.HartleyDefs
public import OAI.Yamabe.Sobolev.ModesDefs

namespace OAI

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}

/-- Evaluate Fourier-Hartley modes at a torus point. Valid above critical order. -/
@[expose]
def Modes.eval (a : Modes ι E s) : UnitAddTorus ι → E := synthesize a.coef

open scoped Classical in
/-- Analyse into Fourier-Hartley modes when possible, zero otherwise. -/
def modeOf (s : ℝ) (f : UnitAddTorus ι → E) : Modes ι E s :=
  if h : WeightedSquareSummable s (hartleyCoefficient f) then ⟨hartleyCoefficient f, h⟩ else
    ⟨0, by simp [WeightedSquareSummable]⟩

lemma coef_modeOf {f : UnitAddTorus ι → E} (h : WeightedSquareSummable s (hartleyCoefficient f)) :
    (modeOf s f).coef = hartleyCoefficient f := by simp [modeOf, h]

end Yamabe.Sobolev

end

end

end OAI
