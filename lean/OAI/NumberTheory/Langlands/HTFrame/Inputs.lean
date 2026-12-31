module

public import OAI.NumberTheory.Langlands.HTFrameAPI
public import OAI.NumberTheory.Langlands.GeoAPI

/-!
# Interface to the de Rham theory
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open ArithmeticGeometry.Langlands

open FRep Module

variable [PeriodRings]

/-- Bundle of local results ultimately supplied by the de Rham theory,
including the graded comparison isomorphism in frame form. -/
structure Inputs (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] : Prop where
  closure : GeoLocalClosure K p
  iff_admissible {X : FRep (QpBar p) (AbsGal K)} (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) :
    X.LocalGeometric ↔ X.IsContinuous ∧ X.DRAdmissible c.galMap.toMonoidHom
  iso {X Y : FRep (QpBar p) (AbsGal K)} (e : X.Iso Y) : X.localHT = Y.localHT
  frame {X : FRep (QpBar p) (AbsGal K)} (h : X.LocalGeometric)
      (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
      (τ : PEmbedding p K) (σ : Gp p) (hσ : ∀ x, c.bar (σ (τ.1 x)) = algebraMap K _ x)
      {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι (QpBar p) X) :
    ∃ w M, IsFrame c σ (X.toMatrix b) w M ∧
      X.htLabels c.galMap.toMonoidHom (c.labelEquiv hc τ) = Finset.univ.val.map w

def AllInputs : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime], Inputs K p

end OAI.NumberTheory.Langlands.HTFrame
