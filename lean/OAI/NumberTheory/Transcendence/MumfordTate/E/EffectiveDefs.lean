module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.TensorOracleDefs
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs

/-!
# Effective rational monodromy: output tasks

* `ComputeEquations`: low-degree equations and exceptional primes.
* `EffectiveConclusion`: conclusion package for Theorem E, effective part.

We also give interface propositions for deriving it from tensor orbit oracles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Effective Matrix Groups

section

variable {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n] [ERep n]
variable (ρ : Γ →* GL n ZHat)

/-- Compute equations to each degree bound, and exceptional primes. -/
def ComputeEquations : ETask :=
  INPUT b : ℕ, FIND z : ℕ × List (MvPolynomial (Bool × n × n) ℤ),
    EquationsCert ρ b z.1 z.2

/-- Effective conclusions of Theorem E.

`OrbitExact` computes the split coordinates for the minimal subspace W_e
(by the `minimal` field of `Conclusion`) and a level. Given any such
certificate, `OrbitCongruences` computes a congruence description. -/
def EffectiveConclusion : ETask :=
  ensureE (Conclusion ρ)
    (OrbitExact ρ ∧ₑ OrbitCongruences ρ ∧ₑ ComputeEquations ρ)

/-- Task for a guard representation: finite images and tensor orbit oracle. -/
def InputData : ETask :=
  rhoData ρ ∧ₑ TensorOracle ρ

/-- Given preprocessing for a target representation in the form of
a tensor expression and two rational matrices expressing its operators,
compute effective conclusions. This formulation applies also to a
pure change of lattice or basis. -/
def EffectiveOnExtract : ETask :=
  ALL (m : Type) [DecidableEq m] [Fintype m] [ERep m], finData m ⟶ₑ
  INPUT (e : TensorExpr) (A : Matrix m (e.idx n) ℚ) (B : Matrix (e.idx n) m ℚ),
  ALL (τ : Γ →* GL m ZHat) (_ : Extract τ (e.eval.comp ρ) A B), EffectiveConclusion τ

end

/-- Algorithmic principle from guard data. -/
class EffectiveOfData : Prop where
  direct : Can (ALL (Γ : Type) [Group Γ] (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (ρ : Γ →* GL n ZHat), finData n ⟶ₑ InputData ρ ⟶ₑ EffectiveConclusion ρ)
  onExtract : Can (ALL (Γ : Type) [Group Γ] (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (ρ : Γ →* GL n ZHat), finData n ⟶ₑ InputData ρ ⟶ₑ EffectiveOnExtract ρ)

end OAI.NumberTheory.Transcendence.MumfordTate.E
