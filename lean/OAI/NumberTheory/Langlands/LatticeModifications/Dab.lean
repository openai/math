module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Wages at a station

We include the factor of σ (scores and volume normalization) in `wage`.
`dab` is the unary-slot pigment; it accounts for reservations and uses
actual chip widths, not badge names alone.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
noncomputable section

namespace Schedule

variable {Leg : Type} {c : ClockData Leg} (s : Schedule c)
  (x : Badge → Chip) (P : Reserve)

/-- Unary pigment with reservations. -/
def dab (A : Badges) : c.Pigment → ℝ :=
  ∑ b ∈ A, ((x b).width * WorkerSet.width (P b)) • c.ink (s.side b.col) (s.color b.col)

variable [Fintype Leg]

def wage (A : Badges) : ℝ :=
  s.sigma A * ∏ j ∈ A.slots, c.lenRR 0 (c.bleed (s.dab x P (A.atSlot j)))

end Schedule

def WorkerSet.Persists (w : WorkerSet) : Prop := ∀ n : ℕ, ∃ k ≥ n, w k = true

namespace Station

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} (r : Station I l y) (U : UFrame I)

def Live (P : Reserve) (A : Badges) : Prop :=
  ∀ j ∈ A.slots, ∀ b, FastestChip U (A.atSlot j) r.x (Function.swap r.micro) b →
    WorkerSet.Persists (P b)

lemma live_top (A) : r.Live U ⊤ A :=
  fun _ _ _ _ n => ⟨n, le_rfl, rfl⟩

end Station
end
end OAI.NumberTheory.Langlands.LatticeModifications
