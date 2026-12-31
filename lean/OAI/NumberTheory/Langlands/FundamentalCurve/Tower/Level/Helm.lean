module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EchoBid.Echo

/-!
# Square setup API
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}
open Pairing ED Forms
variable [Points B.k] [Division] [Algebra K0 B.k] [Points.FramesAPI B.k]
variable {m : Metering (L.groundKit H)}
variable [Pattern.CylRules L.ground.K]

@[expose] public section

variable (m w)

structure Helm : Prop where
  launch : Launch (yDock H w) (yRack H w.S) m
  legs (i) : (yVent w i).Supplies (cabin H w).m w.C (w.unary i).toAddMonoidHom
  toll : Spool.Toll (cabin H w).m Subtype.val w.graph (-w.graph)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
