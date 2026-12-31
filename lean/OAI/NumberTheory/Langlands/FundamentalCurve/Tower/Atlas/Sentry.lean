module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.Profile.Margin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Regular sentry between profile and margin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Atlas

variable [LevelSourceAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid]


theorem sentry (x : Profile T.K)
    (hx : ∀ᵐ z ∂kappa T.K, LowerSemicontinuousAt x.toFun z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D E : Profile T.K, D.Margin E ∧ E ≤ x ∧ x.mass - D.mass ≤ ε ∧
      ∀ w, 0 ≤ w → (A.tape.T w).Rational (A.label.kernel w E) := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨f,hf,hfx,-,hfε⟩ := Profile.exists_continuous_minorant hx hp
  obtain ⟨g,hg,hgε⟩ := Profile.exists_margin hf.lowerSemicontinuous hp
  obtain ⟨E,hE,hEl,hgE,hEf⟩ :=
    A.isTape.separation.sandwich A.labelValid A.tapeValid hg.continuous.upperSemicontinuous
      hg.lsc hg.lt
  obtain ⟨D,hD,hDε⟩ := Profile.exists_margin hEl hp
  refine ⟨D,E,hD,hEf.trans hfx,?_,fun _ => hE.kernel_rat A.labelValid A.tapeValid⟩
  rw [Profile.dist_of_le hfx] at hfε
  rw [Profile.dist_of_le hg.le] at hgε
  rw [Profile.dist_of_le hD.le] at hDε
  linarith [Profile.dist_of_le hgE, dist_nonneg (x := g) (y := E)]

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
