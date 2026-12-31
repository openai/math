module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bench
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Valid
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-!
# The stage existence condition

At a fixed arithmetic level, action and mode, `HasStage` is the output
of the whole variation construction. There are two ultrafilters U,V.
Neutral ultralimit for U houses the oracle and amplifiers; along a map V→U
we transport to outer ultralimit raw (ultimate vertical stage).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open ArithmeticIntersections Spindle

variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable (M : ModeAlg)
variable {G : Type} [Group G] [TopologicalSpace G]
variable (D : R.wires.SubRightAct (TimeGroup G)) (π : TimeGroup G → M.Mat)

def HasOuter {I : Type} (U : UFrame I) : Prop :=
  ∃ (J : Type) (V : UFrame J) (_ : V.CI)
    (b : Rack (Clear U R) V R) (r : Rig M b)
    (H : r.stage.Horizons) (T : Bench M b D),
    (∃ pr : V.Reindex U, b.amp = pr.rankedT _) ∧
    r.stage.Valid H ∧ Ready π H T

def HasStage : Prop :=
  ∃ (I : Type) (U : UFrame I), U.CI ∧ HasOuter M D π U

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

