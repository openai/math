module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceHinge
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI

/-!
# Rich diagonal existence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

class HingeAPI : Prop where
  hinged {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) :
    ∃ (e : T.Active y) (d : e.Diagonal), e.Valid ∧ d.Good ∧ ∀ v, d.Hinged v

theorem HingeAPI.diagonal (h : HingeAPI) : DiagonalAPI := by
  constructor
  intro B _ _ T _ _ J _ y
  obtain ⟨e,d,he,hd,_⟩ := h.hinged T y
  exact ⟨e,d,he,hd⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
