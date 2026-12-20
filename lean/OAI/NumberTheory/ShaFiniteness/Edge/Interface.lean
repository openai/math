module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaFiniteness.Edge.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

/-- Effect of revealing the packet's extra digit on pairing against the priced tags. -/
def TensorModel.digit [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
    (p : Packet u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

class EdgeCollision : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
      (p p' : Packet u) (e : Fin u.d → ℤ) :
    T.digit q p e = T.digit q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ) (p : Packet u) :
    ∃ e : Fin u.d → ℤ, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4

end OAI.NumberTheory.ShaFiniteness
