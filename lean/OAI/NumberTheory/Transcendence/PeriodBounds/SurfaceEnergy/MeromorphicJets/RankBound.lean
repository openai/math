module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.MovingCenters
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetBounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# JetFactorization: target rank bound with controlled scalar switches (§C12)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology Kronecker

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- Replicate over an auxiliary register ι. -/
def batch (ι : Type) [DecidableEq ι] {m l : ℕ} (T : Matrix (ρ × Fin m) (ρ × Fin l) ℂ) :
    Matrix (ρ × ι × Fin m) (ρ × ι × Fin l) ℂ :=
  .of fun (a, i, k) (b, j, s) => if i = j then T (a,k) (b,s) else 0

/-- Register-frame action on each sheet and mode. -/
def swivel (U : ι → Matrix ρ ρ ℂ) (n : ℕ) :
    Matrix (ρ × ι × Fin n) (ρ × ι × Fin n) ℂ :=
  .of fun i j => if i.2 = j.2 then U i.2.1 i.1 j.1 else 0

namespace Seed
variable (s : Seed S (ι ⊕ ι)) (P : ι ⊕ ι → Port S)

/-- The graph block, left negative to right nonnegative. -/
def block (m n : ℕ) : Matrix (ι × Fin m) (ι × Fin n) ℂ :=
  .of fun i j => s.G P (.inr i.1) (.inl j.1) i.2 j.2

def JetFactorization (K : ℕ) (n : ℕ) (ε : ℝ) (U W : ι → Matrix ρ ρ ℂ)
    {m l : ℕ} (T : Matrix (ρ × Fin m) (ρ × Fin l) ℂ) : Prop :=
  let I := (1 : Matrix ρ ρ ℂ)
  ∃ (A : Matrix (ι × Fin n) (ι × Fin l) ℂ)
    (B : Matrix (ι × Fin m) (ι × Fin n) ℂ)
    (E : Matrix (ι × Fin n) (ι × Fin n) ℂ),
    eBound A (ε*n) ∧ eBound B (ε*n) ∧ eBound E (-ε⁻¹*n) ∧
    (batch ι T -
      (I ⊗ₖ B) * swivel W n * (I ⊗ₖ (s.block P n n + E)) * swivel U n * (I ⊗ₖ A)).rank ≤
        K * Fintype.card ρ

def UniformJetFactorization (D : S → ℕ) : Prop :=
  ∃ K, ∀ ε > 0, ∃ r > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ] (U V W : ι → Matrix ρ ρ ℂ),
      (∀ i, W i * V i = 1) →
      ∀ m l, 2*l ≤ n → 2*m ≤ n →
        ∀ δ η : ℂ, ‖δ‖ ≤ r → ‖η‖ ≤ r →
          ∀ T : Matrix (ρ × Fin m) (ρ × Fin l) ℂ,
            MovingCenters P D δ η U V T → s.JetFactorization P K n ε U W T

end Seed

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
