module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basis

/-!
# Returning disks for a moving path basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real PathProfiles Holonomy
open scoped Topology Matrix.Norms.L2Operator

/-- The two punctures, as complex numbers. -/
def puncture (p : Pole) (i : Bool) : ℂ := p.emb i

/-- Base-disk conclusion with one varying endpoint and comparison matrix
controlled in the moving basis (scale H to the degree). -/
def PathReturns : Prop :=
  ∀ (p : Pole) (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ H : ℝ, 1 ≤ H → ∀ (x : Holonomy.Site p ι) (i : Coord ι) (t : ℂ),
          Clear (puncture p) (A * H) (x i).z → dist (x i).z t ≤ exp (A * H) →
          ‖(moving n H x).val‖ ≤ A →
            ∃ d : ℂ → Dot p,
              (∀ z ∈ closedBall 0 1, ∀ᶠ w in 𝓝 z, ContinuousAt d w) ∧
              d 0 = x i ∧
              (∀ z ∈ closedBall 0 1, ‖(moving n H (x.slot i (d z))).val‖ ≤ B) ∧
              Returns (puncture p) H B ε (x i).z t (Dot.z ∘ d)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
