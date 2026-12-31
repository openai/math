module

public import OAI.NumberTheory.Langlands.Param.SpDefs
public import OAI.NumberTheory.Langlands.Param.TimeBlockDefs

/-!
# Blocks of a finite local parameter

This decomposition requires only `HasTime`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {W : Type*} [Group W] [TopologicalSpace W] [HasTime W]

/-- A single irreducible parameter in time-unitary normal form. -/
def block (σ : UDual W) (x : ℝ) (h : ℕ) : Param (W × SU2) :=
  (timeBlock σ x).sp h

@[simp] theorem dim_block (σ : UDual W) (x : ℝ) (h : ℕ) :
    (block σ x h).dim = σ.dim * (h + 1) := by
  rw [block, dim_sp, dim_timeBlock]

/-- Block decomposition. -/
def blocks (P : Param (W × SU2)) : Multiset (UDual W × ℝ × ℕ) :=
  P.decode (fun b => block b.1 b.2.1 b.2.2) (fun _ => True)

end OAI.NumberTheory.Langlands.Param
