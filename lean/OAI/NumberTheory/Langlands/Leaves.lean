module
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.LiftSetupRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.Harmonic.WeightPull
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Descent

/-! # System of proposed lift maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

namespace Leaf
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Also with the chart properties for reduction. -/
structure Ample (l : U.Leaf V) (X) : Prop extends l.Ready X where
  good : U.Good
  abundant : letI := good; U.Abundant X
  redChart : U.RedChart X

end Leaf
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
variable (g : Game G k) {A : Arena G} (s : Scores A g.R)

omit [Points k] in
theorem SetupRules.direct {g : Game G k} {s : Scores A g.R}
    (h : g.SetupRules s) (r o) :
    (g.cSetup r s o).Compare (g.xSetup s o) (g.enter r) .id where
  mapping X :=
    let hd := ((h.enter r o).mapping X).comp
      ((h.compare _ _ (h.via r o)).mapping X)
    by simpa only [Category.id_comp] using hd
  ord := (h.enter ..).ord

variable (o : G.Retained) (H : Harmonic G.K)

/-- Partial lifts on X. -/
structure StackLeaves (x : (g.xSetup s o).Leaf (Legs 1 H)) : Prop where
  setup : g.XSetupRules s
  ample : x.Ample (g.origin _)
  unary : x.Unary
  turn (z) : x.Transports x ((setup.works o).turn z)
    ((H.pullLegs (Context.shift _ z)).restrictScalars ℝ)

/-- Partial lifts on C and its positive powers. -/
structure CurveLeaves (y : (g.cSetup true s o).Leaf (Legs 1 H))
    (p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)) : Prop where
  setup : g.SetupRules s
  ample : y.Ample (g.board true true _)
  unary : y.Unary
  turn (z) : y.Transports y (setup.cTurn true o z)
    ((H.pullLegs (Context.shift _ z)).restrictScalars ℝ)
  powerAmple (P) : (p P).Ample (g.board true true _)
  powerSub {P Q} (f : P ⟶ Q) :
    (p Q).Transports (p P) (setup.powerSub true o f) ((H.pullLegs f.sub).restrictScalars ℝ)
  powerCoord (P i) : y.Transports (p P) (setup.powerCoord true o P i)
    ((H.pullLegs (Context.coord _ i).toOne).restrictScalars ℝ)
  one : y.Transports (p _) (setup.powerOne true o) (.id _ _)
  oneSymm : (p _).Transports y (setup.powerOneSymm true o) (.id _ _)

/-- Joint system on X and C and its powers. -/
structure Leaves (x : (g.xSetup s o).Leaf (Legs 1 H))
    (y : (g.cSetup true s o).Leaf (Legs 1 H))
    (p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)) : Prop where
  stack : g.StackLeaves s o H x
  curve : g.CurveLeaves s o H y p
  direct : y.Transports x (curve.setup.direct true o) (.id _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
