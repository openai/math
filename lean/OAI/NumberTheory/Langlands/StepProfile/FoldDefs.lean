module

public import OAI.NumberTheory.Langlands.BandDefs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Group.End

/-!
# Folding step profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*}

/-- Folded profile. Use with `0 < L`.

Example sign convention: slope translation `L = log p`, labels transform by
*inverse* arithmetic Frobenius (if labels are read via y ↦ g(y)).
-/
def StepProfile.fold (x : StepProfile G) (L : ℝ) (e : Equiv.Perm G) (s : ℝ) (g : G) : ℝ :=
  ∑' i : ℤ, x (s + i * L) ((e ^ i) g)

end OAI.NumberTheory.Langlands
