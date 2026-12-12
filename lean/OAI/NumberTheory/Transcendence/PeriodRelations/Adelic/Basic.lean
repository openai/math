module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Varying comparisons and horizontal values — coordinate interface

This layer doesn't impose any geometry. It records period matrices indexed
by the complex embedding and a complex parameter. For usage and provenance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Matrix Filter Groups
open scoped Topology

/-- A varying comparison (column vectors; direction Betti → de Rham).
Arguments are a conjugation of all algebraic data, then the value of
the parameter. Only use on suitable domain; in particular we allow arbitrary
junk return outside the domain. For horizontal values only the germ near 0
and value at 1 matter. -/
abbrev Pack (n : Type) [DecidableEq n] [Fintype n] :=
  (qbar →+* ℂ) → ℂ → GL n ℂ

abbrev PackPred := ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n], Pack n → Prop

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def Pack.sum (P : Pack n) (Q : Pack m) : Pack (n ⊕ m) :=
  fun σ z => glSum (P σ z, Q σ z)

def Pack.kronecker (P : Pack n) (Q : Pack m) : Pack (n × m) :=
  fun σ z => glTens (P σ z, Q σ z)

def Pack.dual (P : Pack n) : Pack n := fun σ z => glDual (P σ z)

/-- Conjugate algebraic data including the de Rham frame. -/
def Pack.twist (P : Pack n) (τ : qbar →+* qbar) : Pack n := fun σ => P (σ.comp τ)

/-- Evaluation of a series; use in the convergence region. -/
def sval {F : Type*} [NormedField F] (σ : qbar →+* F) (a : PowerSeries qbar) (z : F) : F :=
  ∑' k : ℕ, σ (PowerSeries.coeff k a) * z ^ k

variable {p : ℕ} [Fact p.Prime]

/-- Strictness of §2, including radius >1 at one specified place. -/
structure Strict (i : qbar →+* PadicAlgCl p) (a : PowerSeries qbar) : Prop where
  finite : ∃ K : IntermediateField ℚ qbar,
    FiniteDimensional ℚ K ∧ ∀ k, PowerSeries.coeff k a ∈ K
  arch (σ : qbar →+* ℂ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k, ‖σ (PowerSeries.coeff k a)‖ ≤ C ^ (k+1)
  denom : ∃ C : ℕ, ∀ k, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ (k+1) ∧
    ∀ j ≤ k, IsIntegral ℤ ((D : qbar) * PowerSeries.coeff j a)
  decay : ∃ C r : ℝ, 1 < r ∧ ∀ k, ‖i (PowerSeries.coeff k a)‖ * r ^ k ≤ C

/-- A horizontal value. No separate ODE requirement is used: we ask directly
for the meromorphic germ with pointwise rational Betti condition, at every
embedding. In a Gauss–Manin variation this already expresses horizontality. -/
def IsGen (i : qbar →+* PadicAlgCl p) (P : Pack n) (x : n → PadicAlgCl p) : Prop :=
  ∃ (d : PowerSeries qbar) (a : n → PowerSeries qbar), Strict i d ∧
    (∀ j, Strict i (a j)) ∧ sval i d 1 ≠ 0 ∧
    (∀ j, x j = sval i (a j) 1 / sval i d 1) ∧
    ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ b : n → ℚ,
      (fun j => sval σ (a j) z / sval σ d z) =
        (P σ z).val *ᵥ (fun j => (b j : ℂ))

/-- Archimedean coefficient field. -/
def archAt (V : PackPred) : IntermediateField ℚ ℂ :=
  qbar ⊔ IntermediateField.adjoin ℚ {a |
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (P : Pack n),
      V P ∧ ∃ j k, (P (algebraMap qbar ℂ) 1).val j k = a}

def genSet (V : PackPred) (i : qbar →+* PadicAlgCl p) : Set (PadicAlgCl p) :=
  {a | ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n)
      (P : Pack n) (x : n → PadicAlgCl p), V P ∧ IsGen i P x ∧ ∃ j, x j = a}

/-- Horizontal coefficient field, allowing any embedding. -/
def fieldAt (V : PackPred) (p : ℕ) [Fact p.Prime] : IntermediateField ℚ (PadicAlgCl p) :=
  algebraicClosure ℚ (PadicAlgCl p) ⊔ IntermediateField.adjoin ℚ (⋃ i, genSet V i)

/-- Membership in the linear locus in complex de Rham coordinates. -/
def InSpan (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p) (z : n → ℂ) : Prop :=
  ∀ a : n → qbar, (i ∘ a) ⬝ᵥ x = 0 → ((algebraMap qbar ℂ) ∘ a) ⬝ᵥ z = 0

/-- Rationality on the Betti side of all linear relations on a tuple. -/
def LinearDesc (i : qbar →+* PadicAlgCl p) (P : GL n ℂ) (x : n → PadicAlgCl p) : Prop :=
  ∀ y, InSpan i x (P.val *ᵥ y) → ∀ σ : ℂ ≃+* ℂ, InSpan i x (P.val *ᵥ (σ ∘ y))

/-- Rationality on linear loci of generators. -/
def LinearLocus (V : PackPred) : Prop :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (P : Pack n), V P →
    ∀ (p : ℕ) [Fact p.Prime] (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p),
      IsGen i P x → LinearDesc i (P (algebraMap qbar ℂ) 1) x

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
