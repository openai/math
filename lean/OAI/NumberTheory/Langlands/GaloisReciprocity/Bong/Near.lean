module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FinPlace.OverPrime
public import OAI.NumberTheory.Langlands.FRep.Weights

/-! # A simultaneous near-identity assertion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open _root_.NumberField Filter
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-- One request: an eigenvalue packet at a chosen comparison. -/
structure Packet where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  X : FRep (QpBar p) (AbsGal F)
  ι : QpBar p ≃+* ℂ

attribute [instance] Packet.field Packet.numberField

variable {p} [PeriodRings]

def Packet.Ok (A : Packet p) : Prop :=
  A.X.Geometric ∧ A.X.HasWeight A.ι 0 ∧ 0 < A.X.dim

/-- Split completely in the field, good, eigenvalues near one. -/
def Packet.Near (A : Packet p) (δ : ℝ) (q : Nat.Primes) : Prop :=
  (FinPlace.placesOver A.F q).card = Module.finrank ℚ A.F ∧
  ∀ v : FinPlace A.F, v.p = q → A.X.Good v ∧
    ∀ z ∈ A.X.aFrobRoots v, ‖A.ι z - 1‖ < δ

/-- Positive-density simultaneous hits in every sufficiently late log-window. -/
def NearIdentity : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (A : I → Packet p),
  (∀ i, (A i).Ok) → ∀ δ > 0, ∀ ε > 0, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset Nat.Primes,
      c * (Real.exp t / t) ≤ S.card ∧
      ∀ q ∈ S, Real.log (q : ℕ) ∈ Set.Ico t (t + ε) ∧ ∀ i, (A i).Near δ q

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

