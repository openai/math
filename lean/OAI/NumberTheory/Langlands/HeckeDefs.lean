module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Complex.Basic

/-!
# Local characters
-/

@[expose] public section

/-- A continuous complex character takes values in the unit circle. -/
def OAI.NumberTheory.Langlands.ContinuousMonoidHom.IsUnitary {G : Type*} [Monoid G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) : Prop :=
  ∀ g, ‖(χ g : ℂ)‖ = 1

namespace OAI.NumberTheory.Langlands

/-- Continuous (quasi-)character of the multiplicative group. Intended primarily for
local fields. -/
abbrev LocalChar (K : Type) [Field K] [TopologicalSpace K] := Kˣ →ₜ* ℂˣ

-- Pin the type of this instance to the syntactic monoid on ℂˣ inferred in
-- the continuous hom type. This helps unification (e.g. rw [mul_comm]
-- and simp with inv_inv on characters).
noncomputable instance instCommGroupChar (G : Type*) [Monoid G] [TopologicalSpace G] :
    CommGroup (G →ₜ* ℂˣ) := inferInstance

end OAI.NumberTheory.Langlands
