module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EchoBid.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull

/-!
# Cost quotation criterion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}
@[expose] public section

variable [ContinuousConstSMul L.ground.Z L.ground.Pt]

set_option backward.isDefEq.respectTransparency.types false in
structure Quote (w : Bay L.ground) where
  r : EchoBid (L := L) w
  p : C_c(L.CompactPt, ℝ)
  q : C_c(L.CompactPt, ℝ)
  fits : ∀ x ∈ ({p,q,L.ground.turn r.f p,L.ground.turn r.f q} : Set _),
    tsupport x ⊆ (w.C : Set _)
  α : C_c(L.CompactPt, ℝ)
  gap : Gap w.C 0 α
  lo : w.Disc
  hi : w.Disc

namespace Quote

variable (Q : Quote (L := L) w)

/-- Graph order estimates: reference mixed denominator backward,
live mixed denominator forward. -/
def plus : w.Bill :=
  w.unary 1 (-Q.r.note Q.hi - Q.α) + w.graph Q.lo
def minus : w.Bill :=
  w.unary 1 (Q.r.note Q.lo - Q.α) + -w.graph Q.hi

/-- Radix order estimates: live unary backward, reference unary forward. -/
def add : w.Bill :=
  w.unary 0 (Q.q - Q.α) + w.unary 1 (L.ground.turn Q.r.f Q.p - Q.α)
def sub : w.Bill :=
  w.unary 0 (Q.p - Q.α) + w.unary 1 (L.ground.turn Q.r.f Q.q - Q.α)

end Quote

open ED Pairing Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]

/-- Quantitative conclusion. -/
def Weigh (w : Bay L.ground) (m : Metering (L.groundKit H)) : Prop :=
  ∀ (Q : Quote (L := L) w) (a b : w.Disc), Q.lo.Inside a → b.Inside Q.hi →
  ∀ z zf δ, 0 ≤ δ → Mission m w.S a.face b.face Q.p Q.q Q.r.f z zf δ →
  ∀ (y e : w.Bill) ε,
    (yDock H w).o.Fits w.support y → (yDock H w).o.Fits w.support e →
    y - e ≤ Q.plus + Q.add → -y - e ≤ Q.minus + Q.sub →
    10 * (Q.r.f.scale + 1) * δ < ε →
    (yDock H w).Accepts m (z - zf) y e ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
