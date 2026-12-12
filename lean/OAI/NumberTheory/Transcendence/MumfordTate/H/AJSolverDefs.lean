module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Groups Matrix Function
open scoped TensorProduct

variable {K : IntermediateField ℚ ℂ} {b : Type} [DecidableEq b] [Fintype b]

/-- Betti-étale coordinates for comparison with a system. -/
structure Coords (B : Space (GK K)) (Y : Sys K b) where
  z : B.arch.M → b → ℤ
  arch : B.arch.D ≃ₗ[ℂ] (b → ℂ)
  et (p : Nat.Primes) : (B.et p).Q ≃ₗ[ℚ_[p]] (b → ℚ_[p])
  arch_j (x i) : arch (B.arch.j x) i = z x i
  et_j (p x i) : et p (1 ⊗ₜ B.toEt p x) i = z x i
  surj : Surjective z
  span (p : Nat.Primes) : Submodule.span ℤ_[p] (Set.range (B.toEt p)) = ⊤
  arch_F (x) : x ∈ B.arch.F ↔ arch x ∈ Y.F RI.hod 0
  et_act (p σ x) :
    et p ((B.et p).ρQ σ x) = (Y.rhoAdic p σ).val *ᵥ et p x

variable (P : RSys.Pred K (RI K))

def Realized (B : Space (GK K)) : Prop :=
  ∃ (b : FI) (Y : Sys K b), P Y ∧ Nonempty (Coords B Y)

def RealizedPure (B : Space (GK K)) : Prop :=
  ∃ (b : FI) (Y : Sys K b), P Y ∧ Nonempty (Coords B Y) ∧ Y.PureWeight RI.hod (-1)

/-- Solvability conclusion. -/
structure Soluble : Prop where
  good (B : Space (GK K)) : Realized P B → ∀ p, (B.et p).Good
  solver (B : Space (GK K)) : RealizedPure P B → Space.Solver (Realized P) B

/-- For every number field. -/
def SolubleAll (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Soluble (geo K)

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
