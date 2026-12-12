module

public import Mathlib.Algebra.Algebra.Rat

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for rational-linear operators

Row conditions distinguish scalar operators among semilinear ones. Alternating sums over
cubes bound the differential order. Both are used in `TestFamily.finite_force`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {n : Type*}

local notation "A" => PowerSeries K
local notation "B" => PowerSeries ℂ

abbrev Operator (K : IntermediateField ℚ ℂ) (n : Type*) :=
  (n → PowerSeries K) →ₗ[ℚ] (n → B)

def lift : A →+* B :=
  PowerSeries.map (algebraMap K ℂ)

def constant (v : n → B) (i : n) : ℂ :=
  constantCoeff (v i)

structure TestFamily (K : IntermediateField ℚ ℂ) (n : Type*) (m : ℕ) where
  /-- Eye tests allowed (input, output-check row). -/
  eye : Set ((n → PowerSeries K) × (n → B))
  smul : ∀ {v r}, (v,r) ∈ eye → ∀ a : PowerSeries K, (a • v,r) ∈ eye
  /-- Slopes for cube tests. -/
  slopes : Set (PowerSeries K)
  rich : ∀ k : K, ∃ a ∈ slopes, constantCoeff a = k
  localParameter : ∃ a ∈ slopes, constantCoeff (-1-a) = 0 ∧ coeff 1 (-1-a) = 1

variable {m : ℕ} {τ : TestFamily K n m}

inductive TestFamily.Test (τ : TestFamily K n m)
  | eye (v : n → PowerSeries K) (r : n → B) (ok : (v,r) ∈ τ.eye)
  | cube (v : n → PowerSeries K) (a : Fin (m+1) → PowerSeries K) (ok : ∀ i, a i ∈ τ.slopes)

def cubeInput {q : ℕ} (v : n → A) (a : Fin q → A) (u : Fin q → Bool) : n → A :=
  (∏ i, if u i then a i else 1) • v

def cubeRow {q : ℕ} (a : Fin q → A) (u : Fin q → Bool) : B :=
  ∏ i, if u i then 1 else -lift (a i)

variable [Fintype n]

def TestFamily.Test.holds (T : Operator K n) : τ.Test → Prop
  | .eye v r _ => r ⬝ᵥ T v = 0
  | .cube v a _ => ∑ u, cubeRow a u • T (cubeInput v a u) = 0

def TestFamily.Detects (τ : TestFamily K n m) : Prop :=
  ∀ T : Operator K n,
    (∀ (a : A) v, T (a • v) = lift a • T v) →
    (∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ T v = 0) →
    ∃ b : B, ∀ v, T v = b • (lift ∘ v)

def coord {ι : Type*} (z : ι → K) : Option ι → A
  | none => X
  | some i => C (z i)

structure Coords (K : IntermediateField ℚ ℂ) (n ι : Type*) where
  z : ι → K
  basis : IsTranscendenceBasis ℚ z
  op : Option ι → Module.End ℚ (n → PowerSeries K)
  deriv : ∀ i (a : PowerSeries K), ∃ b : PowerSeries K, ∀ v,
    op i (a • v) = a • op i v + b • v
  self : ∀ i v, op i (coord z i • v) = coord z i • op i v + v
  apart : ∀ i j, i ≠ j → ∀ v, op i (coord z j • v) = coord z j • op i v

variable {ι : Type*}

def Coords.word (c : Coords K n ι) : List (Option ι) → Module.End ℚ (n → A)
  | [] => .id
  | i :: w => (c.op i).comp (c.word w)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
