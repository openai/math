module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rows
public import OAI.NumberTheory.Langlands.Aim
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Tube
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Course
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Slip

/-!
# Mission: algebraic target of mixed construction
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running] {X : L.Spool}
open scoped BenchKit
open Pairing ED Forms
variable [Division] [Algebra K0 B.k]
variable {d : Type} [Fintype d] {H : Harmonic L.ground.K}
local notation "K" => L.groundKit H

@[expose] public section

def freeze (t : Tube L.Z d X) (f : L.Z) : Tube L.Z d X :=
  {t with act := fun _ => t.act f, lat := fun _ => t.lat f}

variable [Points B.k] [Points.FramesAPI B.k]

/-- Each chart realization on the square satisfies this aim estimate. -/
def Aimed (m : Metering K) (t : Tube L.Z d X) (a : ED.Shape d)
    (z : (K).T 2) (δ : ℝ) : Prop :=
  ∀ g (φ : t.C →ₐ[B.k] (K).A ((K).ord 2)), X.Placed g →
    (∀ x c, (K).eval ((K).ord 2) ![x,1] (φ c) = g (t.act x c)) →
    Aim (m.marking ((K).ord 2)) (t.p.map φ) a z δ

/-- A mixed tube good for the target and reference, with both denominator and radix. -/
def Mission (m : Metering K) (S : Set L.Z) (F U : Pattern L.Z)
    (p q : L.CompactPt → ℝ) (f : L.Z) (z zf : (K).T 2) (δ : ℝ) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (X : L.Spool) (t : Tube L.Z d X) (a : ED.Shape d),
    t.Works L.yBack L.hScalar ∧ Aimed m t a z δ ∧ Aimed m (freeze t f) a zf δ ∧
    X.Course (fun x => t.lat x 0) p q δ ∧
    X.Slip (fun x => t.lat x (shapeWidth a)) S F U δ

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
