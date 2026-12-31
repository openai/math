module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air

/-!
# Slate commissioning criterion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}

@[expose] public section

/-- The full slate test: aim and radix on the tube; a high comparison and
rank-filling sequence of low comparisons connected to the desired width. -/
structure Slate.Test (s : Slate d X) (D : Set (Width d))
    (m : Metering (L.groundKit H)) (S : Set L.Z) (F U : Pattern L.Z)
    (p q : L.CompactPt → ℝ) (f : L.Z) (z zf : (L.groundKit H).T 2)
    (δ : ℝ) (a : ED.Shape d) (W : Width d) : Prop where
  good : s.Good D
  shape : shapeWidth a = W
  aim : Aimed m s.air.tube a z δ
  aimf : Aimed m (freeze s.air.tube f) a zf δ
  course : X.Course (fun x => s.air.tube.lat x 0) p q δ
  sandwich : ∃ Ω,
    (∃ V c, Slate.Leads D W V ∧ (s.page V).Peak F U Ω S c ∧
      (s.page W).Budget S c δ) ∧
    ∀ r, r < X.h.rank → ∃ V, Slate.Leads D V W ∧ (s.page V).Pit U Ω r

def Commission (m : Metering (L.groundKit H)) (S : Set L.Z) (F U : Pattern L.Z)
    (p q : L.CompactPt → ℝ) (f : L.Z) (z zf : (L.groundKit H).T 2) (δ : ℝ) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (X : L.Spool) (s : Slate d X), ∃ D a W,
    s.Test D m S F U p q f z zf δ a W

def Casts (m : Metering (L.groundKit H)) : Prop :=
  ∀ {S F U p q f z zf δ}, Commission m S F U p q f z zf δ →
    Mission m S F U p q f z zf δ

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
