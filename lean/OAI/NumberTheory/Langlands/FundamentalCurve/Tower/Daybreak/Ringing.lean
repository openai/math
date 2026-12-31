module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FarGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Day

/-!
Two axes: `true` (active) is moving, `false` is fixed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

/-- Full stage. -/
abbrev roof : T.Level := full

/-- Inputs to the coupling. -/
abbrev Pins (X) := Bool × T.unary.pred X

abbrev both {X} (j : Pins T X) := T.axis j.1 j.2

/-- Far evaluation of inputs (before taking the window). -/
def aperture (z : T.Z) {X} (j : Pins T X) : (roof T).unary.pred X :=
  if j.1 then T.D.action.act z j.2 else j.2

variable [RankQuotients.{0}]

abbrev Scene := (roof T).ground.Far

section
variable {T}
abbrev scenePt (i : Scene T) : (roof T).CompactPt := i.pt
end

/-- The two axes can be heard on a single far window at all apertures. -/
def Ringing (γ : Ultrafilter (Scene T)) : Prop :=
  ∀ (z : T.Z) (s : ℝ) {X} {I : Type}
    (t : PPTrial (Pins T) I X) (b : I → ℝ),
    Tendsto (fun i : Scene T =>
      ((scenePt i).read (i.duration z * s)).val t (aperture T (z / i.jump))
        (fun j => i.duration z * b j) / i.duration z)
      γ (𝓝 ((T.diagRead true false z s).val t (both T) b))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak
