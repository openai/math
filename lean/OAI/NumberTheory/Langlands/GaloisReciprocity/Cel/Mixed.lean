module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed

/-!
# Mixed inequality for cell signals

Interface between stationary process construction and explicit formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup Multiplicative
open scoped ENNReal

/-- Factors through time × cell. -/
def Reads {K C Z : Type*} (l : K → C) (f : TimeGroup K → Z) : Prop :=
  ∀ (x : Multiplicative ℝ) (a b : K), l a = l b → f (x,a) = f (x,b)

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

abbrev Quarters := Nat.Primes × ℕ+

def fore (S : Set Nat.Primes) (Λ : Quarters → Measure (K × K))
    (U V : TimeGroup K → ℝ) : ℝ :=
  (∫ z, U z * Real.exp (-z.1.toAdd / 2) ∂kappa K) *
    (∫ z, V z * Real.exp (z.1.toAdd / 2) ∂kappa K)
  - ∑' q : Quarters,
      (Sᶜ.indicator (fun _ => primeWeight q) q.1) *
      ∫ x : ℝ, ∫ ab, U (ofAdd x, ab.1) * V (ofAdd (x + primeTime q), ab.2) ∂Λ q

structure Mixed {C : Type*} (l : K → C)
    (E : (TimeGroup K → ℝ) → ℝ≥0∞)
    (S : Set Nat.Primes) (Λ : Quarters → Measure (K × K)) : Prop where
  left q : (Λ q).map Prod.fst = haarProb K
  right q : (Λ q).map Prod.snd = haarProb K
  inequality {W U V} : IsSignal W → Reads l W → 0 ≤ W →
    IsSignal U → Reads l U → 0 ≤ U →
    IsSignal V → Reads l V → 0 ≤ V →
    (∀ z, U z * V z = 0) →
    (E (W + U + V) : EReal) + E W ≤ E (W + U) + (E (W + V) : EReal) +
      ↑(fore S Λ U V + fore S Λ V U)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
