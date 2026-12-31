module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto
public import OAI.NumberTheory.Langlands.Motif
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary

/-!
# Bare attainment criterion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac PTensor

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]
open HeckeLFunctions Align

variable {H : Harmonic L.ground.K}

@[expose] public def Fest (j : H →ₗᵢ[ℂ] L.height) (S : Set L.Z) (F U : Pattern L.Z)
    (p q : L.CompactPt → ℝ) (f : L.Z) (t : H ⊗π[ℝ] H) (δ : ℝ) : Prop :=
  ∃ (d e ι : Type) (_ : Fintype d) (_ : Fintype e) (_ : Fintype ι)
    (u v : ι → H) (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (s : L.Libretto d) (D : _) (c : _) (G : Diagram e L.H.B),
    s.Runs D S F U c p q δ ∧
    L.hScalar.Horizontal G ∧ brank (G 0) = 1 ∧
    s.Budget D G (mixedWidth x y) S c δ ∧
    Clean H u v (fun k => L.rowDefect s.slot (x k) (j (u k)))
      (fun k => L.rowDefect G (y k) (j (v k))) f t δ

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
