module

public import OAI.NumberTheory.Langlands.CompactURep

/-!
# Further invariants on unitary classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

variable {G : Type*} [Group G] [TopologicalSpace G] (x y : Class G)

/-- Multiset of eigenvalues. -/
def roots : G → Multiset ℂ := x.toClass.roots

/-- Determinant. -/
def det : G →* ℂ := x.toClass.det

/-- Dimension of the space of intertwiners. -/
def homDim : ℕ := x.toClass.homDim y.toClass

/-- Multiplicity of an irreducible. -/
def mult (u : UDual G) : ℕ := u.val.homDim x

end OAI.NumberTheory.Langlands.URep.Class
