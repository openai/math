module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.DirAll
import OAI.NumberTheory.Langlands.HeckeLFunctions.ZerosAndOpenStrip

/-!
# GRH for Mathlib Dirichlet L-functions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

theorem dirichletGRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1 ∨ χ ≠ 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 ∨ (∃ n : ℕ, s = -n ∧ χ (-1) = (-1)^n) ∨ (¬χ.IsPrimitive ∧ s.re = 0) := by
  exact Dirichlet.zeros_all χ
    (fun ψ => (heckeGRH_and_OpenStrip _ (Dirichlet.unitary ψ)).1) hs hz

end OAI.NumberTheory.Langlands.HeckeLFunctions
