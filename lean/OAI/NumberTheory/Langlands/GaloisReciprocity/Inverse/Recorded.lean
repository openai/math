module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.CompactUnitary
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates

/-!
# Recording as geometric function

Endpoint of the finite interpolation, height bound, P7 geometricity
route, before recognition as a character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
open Filter

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K]

def Recorded (τ : URep K) (h : Nat.Primes → K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ),
    ∃ (f : AbsGal ℚ → QpBar p) (hf : FrobeniusFunction f),
      (translateRep hf.finite).Geometric ∧
      ∀ᶠ v : FinPlace ℚ in cofinite, ∀ n : ℕ,
        τ.char (h v.p ^ n) = ι (f (v.aFrob ^ n))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
