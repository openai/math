module

public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.BZ.Irr.Basic
public import OAI.NumberTheory.Langlands.HilbRep.Sm

/-!
# Smooth class associated to a unitary class (nonarchimedean)

For a nonarchimedean local field, we will show the smooth part is irreducible.
For a general normed field this is just a definition with no assertions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbDual

variable {K : Type} [NontriviallyNormedField K] {n : ℕ} (π : HilbDual (MGL n K))

/-- The isomorphism class of the smooth part (if irreducible; fallback trivial). -/
@[instance_reducible]
def toIrr : BZ.Irr K :=
  BZ.Irr.ofRep π.rep.sm

@[simp] lemma rank_toIrr : π.toIrr.rank = n := rfl

end OAI.NumberTheory.Langlands.HilbDual
