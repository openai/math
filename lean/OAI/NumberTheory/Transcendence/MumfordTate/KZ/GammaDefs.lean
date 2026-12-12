module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Set Filter Topology

open IntermediateField
open scoped Real

/-- Γ at a rational (zero at poles). -/
def gamma (a : ℚ) : ℂ := Complex.Gamma a

def nonpole (a : ℚ) : Prop := ∀ n : ℕ, a ≠ -(n:ℚ)

def z (n : ℕ+) : ℂ := gamma (1/n)

abbrev K := periodField
abbrev Degree := AddCircle (1:ℚ)

def L : IntermediateField K ℂ :=
  IntermediateField.adjoin K (gamma '' {a | nonpole a})

def stage (n : ℕ+) : IntermediateField K ℂ :=
  K⟮z n⟯

/-- A grading presented via a homogeneous basis, one vector for each degree. -/
def HasGrading : Prop :=
  ∃ b : Module.Basis Degree K L, b 0 = 1 ∧
    (∀ d e, ∃ c : K, b d * b e = c • b (d+e)) ∧
    (∀ a : ℚ, ∃ c : K, gamma a = c • (b (a : Degree) : ℂ))

def muLimit : Subgroup (ℕ+ → qbarˣ) where
  carrier := {f | (∀ n, (f n)^(n:ℕ) = 1) ∧
    (∀ m n : ℕ+, (n:ℕ) ∣ (m:ℕ) → (f m)^((m:ℕ)/(n:ℕ)) = f n)}
  one_mem' := by simp
  mul_mem' := by
    rintro _ _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [mul_pow, h₁, h₃], fun m n d => by simp [mul_pow, h₂ m n d, h₄ m n d]⟩
  inv_mem' := by
    rintro _ ⟨h₁, h₂⟩
    exact ⟨by simp [inv_pow, h₁], fun m n d => by simp [inv_pow, h₂ m n d]⟩

abbrev GroupGal := L ≃ₐ[K] L

/-- Krull topology on source; target uses subspace topology from
product of algebraic numbers (each coordinate has finite range). -/
def LimitResult : Prop :=
  ∃ e : ContinuousMulEquiv GroupGal muLimit,
    ∀ σ : GroupGal, ∀ (n : ℕ+) (h : z n ∈ L),
      (σ ⟨z n, h⟩ : ℂ) = (((e σ).val n : qbar) : ℂ) * z n

structure Result : Prop where
  stage_degree (n : ℕ+) : Module.finrank K (stage n) = n
  stage_mono (n m : ℕ+) : (n:ℕ) ∣ (m:ℕ) → stage n ≤ stage m
  union (x : ℂ) : x ∈ L ↔ ∃ n, x ∈ stage n
  galois : IsGalois K L
  limit : LimitResult
  grading : HasGrading
  degree (a : ℚ) : Module.finrank K K⟮gamma a⟯ = a.den

  product (args : List ℚ) (hint : ∃ m : ℤ, args.sum = m) :
    (args.map gamma).prod ∈ periodRing

end OAI.NumberTheory.Transcendence.KZ.Gamma
