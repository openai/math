module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.EmbeddingPackets
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.RamificationInertia.Unramified


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
open NumberField Module

variable {I : Type} {D E : IntermediateField ℚ ℂ}

/-- How many occurrences of a place? -/
def occurrences (P : I → Set (D →+* ℂ)) (v : InfinitePlace D) : ℕ :=
  Nat.card {z : I × (D →+* ℂ) // z.2 ∈ P z.1 ∧ InfinitePlace.mk z.2 = v}

/-- An allotment, using one oriented embedding per place. Each original
occurrence receives at least one place and in fact each packet retains
a uniform mass fraction, even in the sense of embedding mass. -/
structure Allotment (r : ℕ) (P : I → Set (D →+* ℂ)) (h : D ≤ E)
    (Q : I → Set (E →+* ℂ)) : Prop where
  lifted i τ : τ ∈ Q i → τ.comp (IntermediateField.inclusion h).toRingHom ∈ P i
  separate i j τ τ' : τ ∈ Q i → τ' ∈ Q j → InfinitePlace.mk τ = InfinitePlace.mk τ' →
    i = j ∧ τ = τ'
  each i σ : σ ∈ P i →
    ∃ τ ∈ Q i, τ.comp (IntermediateField.inclusion h).toRingHom = σ
  covers (w : InfinitePlace E) :
    0 < occurrences P (w.comap (IntermediateField.inclusion h).toRingHom) →
    ∃ i, ∃ τ ∈ Q i, InfinitePlace.mk τ = w
  mass i : (P i).ncard / (finrank ℚ D : ℝ) ≤ 2 * r * ((Q i).ncard / (finrank ℚ E : ℝ))

/-- Unramified at p. -/
def Unram (D : IntermediateField ℚ ℂ) (p : Nat.Primes) : Prop :=
  ∀ P : Ideal (𝓞 D), P.IsPrime → P.LiesOver (Ideal.span {(p.val : ℤ)}) →
    P.ramificationIdx ℤ = 1

/-- Multiquadratic. -/
def ray (s : Finset Nat.Primes) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ((fun p => (Real.sqrt p.val : ℂ)) '' (s : Set Nat.Primes))

/-- Distinct odd primes, fresh with respect to the data field D. -/
def Fresh (D : IntermediateField ℚ ℂ) (s : Finset Nat.Primes) : Prop :=
  ∀ p ∈ s, p.val ≠ 2 ∧ Unram D p

structure Fields : Prop where
  adjoin (D : IntermediateField ℚ ℂ) [NumberField D] (s : Finset Nat.Primes)
      (fresh : Fresh D s) :
    NumberField (ray s) ∧ IsGalois ℚ (ray s) ∧ IsTotallyReal (ray s) ∧
    D.LinearDisjoint (ray s) ∧
    finrank ℚ (ray s) = 2 ^ s.card ∧
    (∀ p ∈ s, ¬ Unram (ray s) p) ∧
    (∀ K : IntermediateField ℚ ℂ, K ≤ ray s → K ≠ ⊥ → ∃ p ∈ s, ¬ Unram K p)
  fresh (D : IntermediateField ℚ ℂ) [NumberField D] (n : ℕ) (ban : Finset Nat.Primes) :
    ∃ s, Fresh D s ∧ s.card = n ∧ Disjoint s ban ∧ ∀ p, p ∉ s → Unram (ray s) p

structure Distribution : Prop where
  occurs {D : IntermediateField ℚ ℂ} [NumberField D]
      {I : Type} [Finite I] (P : I → Set (D →+* ℂ)) (v : InfinitePlace D) :
    occurrences P v ≤ 2 * Nat.card I
  extension {D E : IntermediateField ℚ ℂ} [NumberField D] [NumberField E]
      {I : Type} [Finite I] (P : I → Set (D →+* ℂ))
      (imag : Complex.I ∈ D) (r : ℕ) (pos : 0 < r) (bound : ∀ v, occurrences P v ≤ r)
      (h : D ≤ E) (degree : finrank ℚ D * r ≤ finrank ℚ E) (home : Option I) :
    ∃ Q, Allotment r P h Q ∧
      ∀ i ∈ home, D.val.toRingHom ∈ P i → E.val.toRingHom ∈ Q i
  supplies_degree {D F : IntermediateField ℚ ℂ} [NumberField D] [NumberField F]
      (ld : D.LinearDisjoint F) :
    NumberField (↥(D ⊔ F)) ∧ finrank ℚ (↥(D ⊔ F)) = finrank ℚ D * finrank ℚ F

open PeriodBounds.HodgeBounds

/-- Application with field existential, in Leaf syntax. -/
def Allocator : Prop :=
  ∀ {I : Type} [Finite I], ∃ C : ℝ, 0 < C ∧
    ∀ L : Leaf I, ∃ L' : Leaf I, ∃ h : L.D ≤ L'.D,
      L.δ ≤ C * L'.δ ∧
      (∀ i σ, σ ∈ L'.P i → σ.comp (IntermediateField.inclusion h).toRingHom ∈ L.P i) ∧
      (∀ i j σ, σ ∈ L'.P i → σ ∈ L'.P j → i = j) ∧
      (∀ i j σ τ, σ ∈ L'.P i → τ ∈ L'.P j → (starRingEnd ℂ).comp σ ≠ τ)

/-- Variant allowing prescription at the identity embedding. -/
def Home : Prop :=
  ∀ {I : Type} [Finite I], ∃ C : ℝ, 0 < C ∧
    ∀ (L : Leaf I) (home : Option I), ∃ L' : Leaf I, ∃ h : L.D ≤ L'.D,
      L.δ ≤ C * L'.δ ∧
      (∀ i σ, σ ∈ L'.P i → σ.comp (IntermediateField.inclusion h).toRingHom ∈ L.P i) ∧
      (∀ i j σ, σ ∈ L'.P i → σ ∈ L'.P j → i = j) ∧
      (∀ i j σ τ, σ ∈ L'.P i → τ ∈ L'.P j → (starRingEnd ℂ).comp σ ≠ τ) ∧
      (∀ i ∈ home, L.D.val.toRingHom ∈ L.P i → L'.D.val.toRingHom ∈ L'.P i)

end OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
