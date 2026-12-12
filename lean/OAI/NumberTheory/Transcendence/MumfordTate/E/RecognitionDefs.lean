module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs

/-!
# Corroborations for Theorem E

Matrix-plus-inverse coordinates for GL throughout.
We record some precise interfaces to equations/ideals, and to the actual
lattices. See the package `Recognition`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open MvPolynomial Matrix Groups

section

variable {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n]
variable (ρ : Γ →* GL n ZHat)

/-- Ideal defines a closed subgroup of GL over R.
1. equations of GL (XY=YX=1) in ideal
2. points in GL form a subgroup on all test algebras.

Default use small R, test algebras; in particular includes coordinate ring
and its tensor square. -/
def IsGroupIdeal (R : Type) [CommRing R] (I : Ideal (MvPolynomial (Bool × n × n) R)) : Prop :=
  (∀ (b : Bool) (i j : n), (glVars n R b * glVars n R (!b) - 1) i j ∈ I) ∧
  ∀ (A : Type) [CommRing A] [Algebra R A],
    ∃ H : Subgroup (GL n A), ∀ g, g ∈ H ↔ ∀ f ∈ I, aeval (glEntries g) f = 0

def piIdeal (R : Type) [CommRing R] [Algebra R ℂ] : Ideal (MvPolynomial (Bool × n × n) R) :=
  GLRelations R (piGroup ρ : Set (GL n ℂ))

/-- All ideal-level identifications at once. -/
structure IdealFacts : Prop where
  rational : IsGroupIdeal ℚ (piIdeal ρ ℚ)
  integral : IsGroupIdeal ℤ (piIdeal ρ ℤ)
  /-- Identity over the algebraically closed field, on ideals. -/
  complex : (piIdeal ρ ℚ).map (MvPolynomial.map (algebraMap ℚ ℂ)) = piIdeal ρ ℂ
  /-- And on points. -/
  locus (g : GL n ℂ) : g ∈ piGroup ρ ↔ ∀ f ∈ piIdeal ρ ℚ, aeval (glEntries g) f = 0
  /-- The ideal used to define residual validity is that of schematic closure. -/
  contraction : (piIdeal ρ ℚ).comap (MvPolynomial.map (algebraMap ℤ ℚ)) = piIdeal ρ ℤ
  extension : (piIdeal ρ ℤ).map (MvPolynomial.map (algebraMap ℤ ℚ)) = piIdeal ρ ℚ
  /-- Given the identification with local Zariski closure in the conclusion,
  there is no other ideal candidate (even specifying just one prime). -/
  unique (h : IsMonodromy ρ (piGroup ρ))
    (p : Nat.Primes) (I : Ideal (MvPolynomial (Bool × n × n) ℚ))
    (hi : ∀ f, f ∈ I.map (MvPolynomial.map (algebraMap ℚ ℚ_[p.val])) ↔
      ∀ γ, eval (glEntries (localRep ρ p γ)) f = 0) :
    I = piIdeal ρ ℚ

/-- Computation of the space in forward variables. Representation of the space
as intersection of a given span with the forward-support space
(linear conditions on the coefficients). -/
def ForwardSpan {b d : ℕ} {l : List (MvPolynomial (Bool × n × n) ℤ)}
    (_h : EquationsCert ρ b d l) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra R ℂ] (_hi : Function.Injective (algebraMap R ℂ))
      (f : MvPolynomial (n × n) R),
    rename (fun a => (false, a)) f ∈ spanEquations R l ↔
      f.totalDegree ≤ b ∧ ∀ g ∈ piGroup ρ, aeval (fun a => g.val a.1 a.2) f = 0

/-- Lattice description as Ẑ-span of integral vectors in W. -/
def LatticeFact (W : Summand n) : Prop :=
  W.over ZHat = Submodule.span ZHat
    ((fun x : n → ℤ => (Int.cast ∘ x : n → ZHat)) ''
      {x | (Int.cast ∘ x : n → ℚ) ∈ W.over ℚ})

end

def Recognition : Prop :=
  (∀ {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n]
    (ρ : Γ →* GL n ZHat),
    IdealFacts ρ ∧ ∀ {b d l} (h : EquationsCert ρ b d l), ForwardSpan ρ h) ∧
  (∀ {n : Type} [DecidableEq n] [Fintype n], ∀ W : Summand n, LatticeFact W)

end OAI.NumberTheory.Transcendence.MumfordTate.E
