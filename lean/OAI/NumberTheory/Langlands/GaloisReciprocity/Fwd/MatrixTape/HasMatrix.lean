module

public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Signal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Motion coefficient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open scoped InnerProductSpace

/-- A continuous finite-dimensional motion representation with a marker. -/
structure MatrixTape (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] where
  d : ℕ
  γ : TimeGroup K →*
      (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
  o : EuclideanSpace ℂ (Fin d)
  cont (a) : Continuous (fun z => γ z a)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

def MatrixTape.coeff (t : MatrixTape K) (z : TimeGroup K) := ⟪t.o, t.γ z t.o⟫_ℂ

/-- Aperture readings give these tests at all stabilizers.
Only a cofinite supply is needed to recognize the coefficient. -/
def MatrixTape.Plays [Stabilizers K] (t : MatrixTape K) (s : Signal)
    (v : FinPlace ℚ) : Prop :=
  ∀ x : PlacePt K, x.rational = .finite v →
    ∀ z ∈ x.D, ∀ j : ℤ, z.1.toAdd = j * logPrime v.p →
      t.coeff z = s.rho v.p j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
