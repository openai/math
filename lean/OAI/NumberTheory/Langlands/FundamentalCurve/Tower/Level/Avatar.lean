module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.ED.Scalar.Calibration
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Table
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Echo

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open _root_.CategoryTheory ED ArithmeticIntersections Forms
open Arith (Signal)

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]

variable (L : T.Level)

/-- Existence of generic evaluation. -/
def Portraits : Prop :=
  ∀ {d : Type} [Fintype d] {D}, L.hScalar.Horizontal (d := d) D →
  ∃ (g : Gauge D (D 0)) (A : CommAlgCat.{0} B.k)
    (p : Framed B.k d A) (ρ : A →ₐ[B.k] L.H.End L.scalarHom (L.H.gen (D 0))),
    let x : Signal L.scalarHom A := ⟨D 0, ρ⟩
    g.e 0 = IsoA.refl _ ∧ g.Based ∧
    (∀ W, Arith.Bundle.Rat (D W) (D 0) (g.e W).hom) ∧
    g.Reads p x.hom ∧ x.Good ∧ Function.Injective ρ ∧ x.Inversive

/-- Compatibility with translation of the operator actions. -/
def vPull (v : Arith.EchoFn L.scalarHom L.height) : Prop :=
  ∀ z : L.Z,
    let m := (L.D.translate false z).toAddMap
    ∃ h : Arith.Between L.scalarHom L.scalarHom m,
      ∀ {A : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A}, x.Good →
        (x.map m h).Good ∧ ∀ p, v (x.map m h) p = L.hPull z (v x p)

/-- Compatibility with evaluation. -/
def vEval (v : Arith.EchoFn L.scalarHom L.height) : Prop :=
  ∀ {d : Type} [Fintype d] {D} (_hD : L.hScalar.Horizontal (d := d) D)
      {A : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A} (_hx : x.Good)
      {p : Framed B.k d A} (_hp : Presents D x.carrier p x.hom) (u),
    (v x (p.phi u)).val = B.heightScalar.vec (L.realDiagram D) (GaussRat.toComplex ∘ u)

/-- Identification with operator stable height: the family height Hilbert
space, equipped with the vectors v(P) specified here, realizes H_st. -/
structure Avatar (v : Arith.EchoFn L.scalarHom L.height) : Prop where
  kernel : Arith.Echo v
  dense : Dense {w | ∃ (A : CommAlgCat.{0} B.k) (x : Signal L.scalarHom A),
    x.Good ∧ w ∈ Set.range (v x)}
  restrict {A C : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A} (hx : x.Good)
    (f : C ⟶ A) (p) : v (x.comp f) p = v x (Phi.map f p)
  spectator {A : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A} (hx : x.Good)
    {X : L.H.Bundle} (hr : 0 < X.rank) :
    (x.left X).Good ∧ ∀ p, v (x.left X) p = v x p
  tr : L.vPull v
  evaluation : L.vEval v

/-- The stable stage theorem. -/
structure StableStage : Prop where
  over (a) : L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a
  portraits : L.Portraits
  symbol : L.hScalar.Calibration L.scalarHom
  isometry : ∃ v, L.Avatar v

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
