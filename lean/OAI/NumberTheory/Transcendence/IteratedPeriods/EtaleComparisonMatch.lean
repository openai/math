module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.PeriodComparison
import OAI.NumberTheory.Transcendence.Groups.RSys.Match

/-!
# Matched comparison systems with étale comparison matrices

Matching cell realizations along a complex field automorphism specifies an
étale comparison matrix for each prime. Tensor operations extend these
specified comparisons to matched systems, and the absolute transport law
compares their algebraic groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open AlgebraicGeometry Groups Matrix RSys

/-- Matches built using the tensor operations. -/
inductive EtaleComparisonMatch (σ : GalC) : MatchPred ⊤ HT ⊤ HT Nat.Primes
  | cell {k : Type} [Field k] {s t : k →+* ℂ}
      {a : Type} [DecidableEq a] [Fintype a]
      {X : Cell (SchFT k)} {i : ℤ} (r : X.Frames s i a) (r' : X.Frames t i a)
      (h : ∀ x, σ (s x) = t x) (hd : r.d = r'.d) :
      EtaleComparisonMatch σ (r.arch ⊤) (r'.arch ⊤) (fun p => PeriodRelations.FiniteMeasurement.signal p h r.b r'.b)
  | unit : EtaleComparisonMatch σ (unit ..) (unit ..) 1
  | sum {a : Type} [DecidableEq a] [Fintype a]
      {X Y : RSys ⊤ HT a} {c : Nat.Primes → GL a ℂ}
      {b : Type} [DecidableEq b] [Fintype b]
      {X' Y' : RSys ⊤ HT b} {c' : Nat.Primes → GL b ℂ} :
      EtaleComparisonMatch σ X Y c → EtaleComparisonMatch σ X' Y' c' →
      EtaleComparisonMatch σ (X.sum X') (Y.sum Y') (fun p => glSum (c p, c' p))
  | tens {a : Type} [DecidableEq a] [Fintype a]
      {X Y : RSys ⊤ HT a} {c : Nat.Primes → GL a ℂ}
      {b : Type} [DecidableEq b] [Fintype b]
      {X' Y' : RSys ⊤ HT b} {c' : Nat.Primes → GL b ℂ} :
      EtaleComparisonMatch σ X Y c → EtaleComparisonMatch σ X' Y' c' →
      EtaleComparisonMatch σ (X.tens X') (Y.tens Y') (fun p => glTens (c p, c' p))
  | dual {a : Type} [DecidableEq a] [Fintype a]
      {X Y : RSys ⊤ HT a} {c : Nat.Primes → GL a ℂ} :
      EtaleComparisonMatch σ X Y c →
      EtaleComparisonMatch σ X.dual Y.dual (fun p => glDual (c p))

theorem EtaleComparisonMatch.tensorClosed (σ) : (EtaleComparisonMatch σ).TensorClosed where
  unit := .unit
  sum := by intro _ _ _ _ _ _ _ _ _ _ _ _; exact .sum
  tens := by intro _ _ _ _ _ _ _ _ _ _ _ _; exact .tens
  dual := by intro _ _ _ _ _ _; exact .dual

theorem EtaleComparisonMatch.tensorClosed_matches (σ) :
    (Matches σ (EtaleComparisonMatch σ)).TensorClosed :=
  (EtaleComparisonMatch.tensorClosed σ).matches σ

/-- Absolute transport with étale comparison matrices and the Tate comparison. -/
class EtaleAbsoluteTransport : Prop where
  transport {σ : GalC} {a : Type} [DecidableEq a] [Fintype a]
      {X Y : RSys ⊤ HT a} {c : Nat.Primes → GL a ℂ} :
    Matches σ (EtaleComparisonMatch σ) X Y c → Transport σ X Y c X.group Y.group
  tate {σ : GalC} :
    Fixes σ qbar → EtaleComparisonMatch σ (archTate ⊤) (archTate ⊤) 1

end OAI.NumberTheory.Transcendence.IteratedPeriods
