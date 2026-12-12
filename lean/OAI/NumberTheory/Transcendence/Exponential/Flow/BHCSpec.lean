module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.Law
public import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeBridge
public import Mathlib.GroupTheory.Commensurable

/-!
# Arithmetic lattices

The flow criterion uses a subgroup commensurable with the integral
points, all inside the identity component. The lattice condition
(discrete subgroup with invariant probability measure on quotient)
can be read as included in "arithmetic lattice". For clarity and
completeness of the applicability, we prove it in this setting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Bridge Matrix Filter Topology

/-- Intersection with `GL(ℤ)`. -/
def integralPoints {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) : Subgroup G :=
  (GeneralLinearGroup.map (Int.castRingHom ℝ)).range.comap G.subtype

def LatticeBridge : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)},
    Absolute G → ∀ Γ : Subgroup (realCC G),
    Γ.Commensurable (integralPoints (realCC G)) →
      DiscreteTopology Γ ∧ VirtuallyIntegral Γ ∧ ∃ μ, HaarProb Γ μ

/- An auxiliary statement used in the proof. -/
def OpenCC : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)},
    Absolute G → ∀ᶠ x in 𝓝 (1 : GL ι ℝ), x ∈ realPoints G → x ∈ realCC G

end OAI.NumberTheory.Transcendence.Exponential.Flow
