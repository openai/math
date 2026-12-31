module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.AG.EO.Euler

/-!
# Stamps on a node

A class in EO on the locus of vanishing has a push along an Euler operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG _root_.CategoryTheory Space locus

variable {k : Type} [Field k]

@[instance_reducible] def onSet (X : Node k) (s : Set X.space.Pt) := X.restrict (incl s)

variable {X : Node k} [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable (e : EStamp X.gd)

def tack : (X.onSet e.supp).E →ₗ[ℚ] X.E :=
  EO.bind Set.Subset.rfl (EO.euler e Set.Subset.rfl)

/-- Condition on the difference across an exchange: the homogeneous
part arises by binding to the Euler operation. -/
def Faces (n : ℕ) (α β : X.E) : Prop :=
  ∃ κ, EO.HasDegree κ (n - 1) ∧ tack e κ = EO.part n (α - β)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
