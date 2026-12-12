module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.RecognitionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExternalTheorem
public import OAI.NumberTheory.Transcendence.Groups.VecSpan


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix
open scoped TensorProduct

variable {K : IntermediateField ℚ ℂ}
  {n u m : Type} [DecidableEq n] [Fintype n]
  [DecidableEq u] [Fintype u] [DecidableEq m] [Fintype m]

section

variable (X : Sys K n) (j : Matrix n u ℚ) (q : Matrix m u ℚ)

/-- Galois-stable rational flag, with coordinates given by j and q. -/
structure StableFlag : Prop where
  inj : Function.Injective j.mulVec
  surj : Function.Surjective q.mulVec
  upper (p : Nat.Primes) (σ : GK K) :
    MatStable (X.rhoAdic p σ).val (vecSpan (algebraMap ℚ ℚ_[p]) j.mulVecLin.range)
  lower (p : Nat.Primes) (σ : GK K) :
    MatStable (X.rhoAdic p σ).val
      (vecSpan (algebraMap ℚ ℚ_[p]) (q.mulVecLin.ker.map j.mulVecLin))

/-- The action induced on the flag quotient. -/
def Induced (A : ∀ p : Nat.Primes, GK K →* GL m ℚ_[p]) : Prop :=
  ∀ (p : Nat.Primes) (σ : GK K),
    let j' := j.map (algebraMap ℚ ℚ_[p])
    let q' := q.map (algebraMap ℚ ℚ_[p])
    ∃ D : GL u ℚ_[p],
      (X.rhoAdic p σ).val * j' = j' * D.val ∧
      (A p σ).val * q' = q' * D.val

end

/-- Stability of the completed coordinate lattice. -/
def PreservesStandard {p : Nat.Primes} (g : GL m ℚ_[p]) : Prop :=
  ∀ v : m → ℚ_[p], (∀ i, ‖v i‖ ≤ 1) → ∀ i, ‖(g.val *ᵥ v) i‖ ≤ 1

structure Monodromy (X : Sys K n) : Prop where
  integralizable : Integralizable (fun z => X.rho z.1 z.2)
  /-- The simultaneous stable lattice. -/
  lattice :
    ∃ b : GL n ℚ, ∀ p : Nat.Primes, ∀ σ : GK K,
      let b' := GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b
      PreservesStandard (b'⁻¹ * X.rhoAdic p σ * b')
  /-- The groups agree in the same coordinates. -/
  coherence (ρ : GK K →* GL n ZHat)
    (h : ∀ p σ, X.rho p σ = realize ρ p σ) :
    piGroup ρ = X.group
  realization (ρ : GK K →* GL n ZHat) :
    (∀ p σ, X.rhoAdic p σ = localRep ρ p σ) ↔
      ∀ p σ, X.rho p σ = realize ρ p σ
  /-- The assertion on a purely étale subquotient, in its given coordinates,
  under the hypothesis of stability of the coordinate lattice.
  Includes arbitrary choice of lattice by choice of q.
  The last conjunct verifies that this flag works as input. -/
  flag {u m : Type} [DecidableEq u] [Fintype u] [DecidableEq m] [Fintype m]
    (j : Matrix n u ℚ) (q : Matrix m u ℚ)
    (stable : StableFlag X j q) :
    (∃! A, Induced X j q A) ∧
    ∀ A, Induced X j q A → (∀ p σ, PreservesStandard (A p σ)) →
      ∃ ρ, (∀ p σ, localRep ρ p σ = A p σ) ∧ Continuous ρ ∧
        Conclusion ρ ∧ FinalFlag X ρ j q
  /-- In particular, on X itself with integral coordinates. -/
  integral (stable : ∀ p σ, PreservesStandard (X.rhoAdic p σ)) :
    ∃ ρ, (∀ p σ, localRep ρ p σ = X.rhoAdic p σ) ∧ Continuous ρ ∧
      Conclusion ρ ∧ FinalFlag X ρ (1 : Matrix n n ℚ) 1

/-- The tensor product identification. -/
def TensorCompletion (W : Summand n) : Prop :=
  (∀ x, x ∈ W.over ℤ ↔ Int.cast ∘ x ∈ W.over ℚ) ∧
  ∃ e : ZHat ⊗[ℤ] W.over ℤ ≃ₗ[ZHat] W.over ZHat,
    ∀ x : W.over ℤ, (e (1 ⊗ₜ x)).val = Int.cast ∘ x.val

/-- Theorem E on geometric systems. -/
structure Theorem : Prop where
  qualitative (K : IntermediateField ℚ ℂ) [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    (X : Sys K n) (hx : Geometric Deep.comparisonPP K X) :
    Monodromy X
  effective : External Deep.comparisonPP
  recognition : Recognition
  tensor {n : Type} [DecidableEq n] [Fintype n] (W : Summand n) : TensorCompletion W

end OAI.NumberTheory.Transcendence.MumfordTate.E
