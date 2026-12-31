module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.TensorBattery

/-!
# Coherent transverse flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

/-- A real family of projection arrows after one common spectator. -/
structure ProjFlag (r : C → ℝ) (X W : C) where
  target (t : ℝ) : C
  proj (t : ℝ) : Mor (X ⊗ₒ W) (target t)

structure ProjFlag.Good {X W : C} (p : ProjFlag r X W) : Prop where
  battery : r W = 1
  size (t) : r (p.target t) = min (r X) (max t 0)
  projects (t) : Projects r (p.proj t) (r (p.target t)) 0
  fac {s t : ℝ} (h : s ≤ t) : ∃ f, p.proj t ≫ₐ f = p.proj s

def Flagged (r : C → ℝ) : Prop :=
  ∀ X, ∀ᶠ W in batteryFilter r, ∃ p : ProjFlag r X W, p.Good

end OAI.NumberTheory.Langlands.Transverse
