module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaAV.SF.Edge.Packet

/- Modified from ShaFiniteness.Edge.Interface; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

/-- Effect of revealing the packet's extra digit on pairing against the priced tags. -/
def TensorModel.digitV [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ)
    (p : PacketV u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

/-- Invariance under packet choice and the edge collision (some direction
with tiny digit discrepancy). Discharged by `edgeCollisionV`. -/
class EdgeCollisionV : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ)
      (p p' : PacketV u) (e : Fin u.d → ℤ) :
    T.digitV q p e = T.digitV q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.Γ) (p : PacketV u) :
    ∃ e : Fin u.d → ℤ, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4

end OAI.NumberTheory.ShaFiniteness
