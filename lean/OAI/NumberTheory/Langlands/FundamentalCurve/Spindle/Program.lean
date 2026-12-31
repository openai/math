module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bench
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Arithmetic program for a radio
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var
open scoped Ac

variable {M : ModeAlg}
variable {R T L : Arith} [R.Full] [T.Full] [L.Compatible] [L.Complete]
variable [Serre.Available.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {J : Type} {V : UFrame J} [V.CI]
variable {s : Arith.Map T L} {D : R.wires.SubRightAct (TimeGroup G)}
variable {b : Rack N V R} {r : Rig M b} {H : r.stage.Horizons}
variable {π : TimeGroup G → M.Mat}

def gain (π : TimeGroup G → M.Mat) (z : TimeGroup G) : M.Mat := Real.sqrt z.scale • π z

variable (s D r π H) in
structure Program : Prop where
  place : Nonempty (Arith.Place R)
  limit : Nonempty (Arith.ALim V (fun _ => R) s)
  window : Window D
  unit (z) : π z ∈ unitary M.Mat
  continuous : Continuous π
  ready : ∃ t : Bench M b D, Ready π H t

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
