module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FlatHub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Printing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Valid

/-!
# Spindle through alignment
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var Mirror
open scoped Ac

class SpindleAPI : Prop where
  print {M : ModeAlg} {R T L : Arith} [R.Full] [T.Full] [L.Compatible] [L.Complete]
    [Serre.Available.{0}] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    {J : Type} {V : UFrame J} [V.CI]
    {s : Arith.Map T L} {D : R.wires.SubRightAct (TimeGroup G)}
    {b : Rack N V R} {r : Rig M b} {H : r.stage.Horizons}
    {π : TimeGroup G → M.Mat}
    [∀ {I : Type} (U : UFrame I), Space (Raw U R)] :
    Program s D r H π → r.stage.Valid H →
    (∀ {I : Type} (U : UFrame I) [U.CI], (flatHub U V R.G).Linear) →
    Printing D (gain π) r.stage

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
