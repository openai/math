module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Radar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge

/-!
# Stage geometry premise

The geometric kit is obtained in an inner neutral ultralimit.
The variation construction takes such a kit as input.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open ArithmeticIntersections Spindle

variable [Serre.Available.{0}]
  {R : Arith} [R.Compatible]
  {G : Type} [Group G] [TopologicalSpace G]

def HasKit (M : ModeAlg) (D : R.wires.SubRightAct (TimeGroup G))
    (π : TimeGroup G → M.Mat) : Prop :=
  ∃ (I : Type) (U : UFrame I) (P : Palette (Clear U R))
    (S : Scene P) (L : Meter M P) (B : Badge P) (H : Radar M D P),
    U.CI ∧ L.Sound S ∧ B.Sound S L ∧ H.Sound L S π

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

