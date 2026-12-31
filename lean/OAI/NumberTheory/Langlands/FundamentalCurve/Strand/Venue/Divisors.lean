module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Distance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw

/-! Profile correspondence on a venue. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Filter Topology

namespace Venue

variable (D : Venue L)

/-- Mean total depth of a gauge (real a.e.). -/
def depth (f : Gauge L.H) (x : L.Pt) : ℝ :=
  (D.total x f.U.quot).toReal / f.B.rank

/-- The sequence represents the indicated profile. -/
def Represents (f : ℕ → Gauge L.H) (P : L.Pt → ℝ) : Prop :=
  Gauge.Effective f ∧ InCone (eta L) P ∧
    Tendsto (fun n => ∫ x, |D.depth (f n) x - P x| ∂eta L) atTop (𝓝 0)

/-- Correspondence of metric monoids, at representative level. -/
structure Correspondence : Prop where
  depth_finite (f : Gauge L.H) : ∀ᵐ x ∂eta L, D.total x f.U.quot < ∞
  depth_inCone (f : Gauge L.H) : InCone (eta L) (D.depth f)
  profile {f} : Gauge.Effective f → ∃ P, D.Represents f P
  seq {P} : InCone (eta L) P → ∃ f, D.Represents f P
  zero : D.Represents (fun _ => .ofIdeal 1) 0
  add {f P g Q} : D.Represents f P → D.Represents g Q →
    D.Represents (fun n => (f n).product (g n)) (P + Q)
  isometry {f P g Q} : D.Represents f P → D.Represents g Q →
    Tendsto (fun n => Gauge.delta (f n) (g n)) atTop
      (𝓝 (∫ x, |P x - Q x| ∂eta L))

  equivalent {f P g Q} : D.Represents f P → D.Represents g Q →
    (Gauge.Equivalent f g ↔ P =ᵐ[eta L] Q)
  exact {f P g Q} : D.Represents f P → Gauge.Effective g → InCone (eta L) Q →
    Gauge.Equivalent f g → P =ᵐ[eta L] Q → D.Represents g Q
  takes (z : L.Z) : Gauge.Takes (L.D.translate false z).c
  translate {f P g} (z : L.Z) : D.Represents f P →
    Gauge.TakenSeq (L.D.translate false z).c f g →
    D.Represents g (fun x => z.scale * P (z • x))

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
