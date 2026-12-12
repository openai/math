module

public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Arithmetic transport with finite-level markers

Analytic marker functions describe the action of complex automorphisms
on the finite reductions of the étale comparison matrices. The domain
may be disconnected, so conjugate points can lie in different components.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix

scoped instance (priority := low) finiteLevelPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n] {U : Set (ι → ℂ)}

namespace FiniteLevelTransport

abbrev FiniteQuotient (n : Type) [DecidableEq n] [Fintype n] (p : Nat.Primes) (m : ℕ) :=
  GL n (ZMod ((p : ℕ)^m))

def reduce (p : Nat.Primes) (m : ℕ) : GL n ℤ_[p] →* FiniteQuotient n p m :=
  GeneralLinearGroup.map (PadicInt.toZModPow m)

def complexEmbedding (p : Nat.Primes) : GL n ℤ_[p] →* GL n ℂ :=
  GeneralLinearGroup.map (Arith.Local.stdEmbInt p)

end FiniteLevelTransport

open FiniteLevelTransport (FiniteQuotient reduce)

structure FiniteLevelTransport (U : Set (ι → ℂ)) (n : Type) [DecidableEq n] [Fintype n] where
  adicMatrix : (p : Nat.Primes) → (ι → ℂ) → GalC → GL n ℤ_[p]
  markerLength : Nat.Primes → ℕ → ℕ
  marker : ∀ p m, (ι → ℂ) → FiniteQuotient n p m → Fin (markerLength p m) → ℂ
  analytic (p m g i) : AnalyticOnNhd ℂ (fun x => marker p m x g i) U
  marker_transport_iff (p m) {x} (hx : x ∈ U) (σ : GalC) (h : σ ∘ x ∈ U) (g g' : FiniteQuotient n p m) :
    σ ∘ marker p m x g = marker p m (σ ∘ x) g' ↔ reduce p m (adicMatrix p x σ) * g = g'
  cocycle (p) {x} (hx : x ∈ U) (σ τ : GalC) (hτ : τ ∘ x ∈ U)
      (h : σ ∘ τ ∘ x ∈ U) :
    adicMatrix p x (σ * τ) = adicMatrix p (τ ∘ x) σ * adicMatrix p x τ

namespace FiniteLevelTransport

variable (D : FiniteLevelTransport U n)

def stabilizerImage (p : Nat.Primes) (x : ι → ℂ) {α : Type*} (a : α → ℂ) :
    Subgroup (GL n ℤ_[p]) :=
  Subgroup.closure {g | ∃ σ : GalC, σ ∘ x = x ∧ σ ∘ a = a ∧ D.adicMatrix p x σ = g}

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

abbrev levelFourMarker (x : ι → ℂ) := D.marker two 2 x 1

/-- Returns after level. `a` are auxiliary numbers. -/
def levelFourImage (x : ι → ℂ) {α : Type*} (a : α → ℂ) : Subgroup (GL n ℤ_[2]) :=
  D.stabilizerImage two x (Sum.elim (D.levelFourMarker x) a)

def complexMatrix (x : ι → ℂ) (σ : GalC) (p : Nat.Primes) : GL n ℂ :=
  complexEmbedding p (D.adicMatrix p x σ)

end FiniteLevelTransport
end OAI.NumberTheory.Transcendence.IteratedPeriods
