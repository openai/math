module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Commission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Sight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spin
public import OAI.NumberTheory.Langlands.Motif

/-!
# Criterion with vertical scene and horizontal list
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
variable {S : Set L.Z} {F U : Pattern L.Z} {c : L.Z → ℝ}
variable {p q : L.CompactPt → ℝ} {f : L.Z} {δ : ℝ}
variable {D : Set (Width d)} {s : Scene d X}
variable {e ι : Type} [Fintype e] [Fintype ι] {G : Diagram e L.H.B}
open scoped PTensor
@[expose] public section

namespace Scene

open CategoryTheory.Langlands

structure Play (s : Scene d X) (D : Set (Width d)) (S : Set L.Z) (F U : Pattern L.Z)
    (c : L.Z → ℝ) (p q : L.CompactPt → ℝ) (δ : ℝ) : Prop where
  good : s.Good D
  zero : 0 ∈ D
  course : X.Course (fun x => s.air.tube.lat x 0) p q δ
  sandwich : ∃ Ω,
    (∃ V ∈ D, Width.Positive V ∧ (s.page V).Peak F U Ω S c) ∧
    ∀ r, r < X.h.rank → ∃ V ∈ D, Width.Positive (-V) ∧ (s.page V).Pit U Ω r

/-- Forecast for rank and cost after pairing with the given horizontal family.
Tape and cap products can be prescribed.
Slot forecast required for all box products (canonically isomorphic). -/
def Forecast (s : Scene d X) (D : Set (Width d))
    (G : Diagram e L.H.B) (W : Width (d ⊕ e)) (S : Set L.Z) (c : L.Z → ℝ) (δ : ℝ) : Prop :=
  ∃ P C, IsBox L.hScalar.target (tensorBi _) D Set.univ s.tape G P ∧
    IsBox L.hScalar.target (tensorBi _) D Set.univ s.cap G C ∧
    brank (P W) = X.h.rank + brank (C W) ∧
    ∀ z, z ∉ S → ∀ A, IsBox L.hScalar.target (tensorBi _)
      Set.univ Set.univ (s.air.slot z) G A →
        bdeg (A W) + bdeg (C W) - bdeg (P W) - c z ≤
          (δ * (z.scale+1)) * X.h.rank

end Scene

def Show (m : Metering (L.groundKit H)) (S : Set L.Z) (F U : Pattern L.Z)
    (p q : L.CompactPt → ℝ) (f : L.Z) (t : H ⊗π[ℝ] H) (δ : ℝ) : Prop :=
  ∃ (d e ι : Type) (_ : Fintype d) (_ : Fintype e) (_ : Fintype ι)
    (u v : ι → H) (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (X : L.Spool) (s : Scene d X) (D : _) (c : _) (G : Diagram e L.H.B) (P : L.Plaque G),
    s.Play D S F U c p q δ ∧ brank (G 0) = 1 ∧
    (∀ Z : L.Spool, Z.h.rank = 1 →
      s.Forecast D (G.post (tRight Z.h.inB)) (mixedWidth x y) S c δ) ∧
    ∃ E J, LiveSight m s.air.tube E ∧ StillSight m P.still.tube J ∧
      Clean H u v (fun k => E (x k) (u k)) (fun k => J (y k) (v k)) f t δ

def Shows (m : Metering (L.groundKit H)) : Prop :=
  ∀ {S F U p q f t δ}, Show m S F U p q f t δ →
    Commission m S F U p q f (spray H 0 1 t) (spray H 1 f t) δ

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
