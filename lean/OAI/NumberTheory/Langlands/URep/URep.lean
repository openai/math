module

public import OAI.NumberTheory.Langlands.CompactUnitary
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# From unitary matrices to Hilbert representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep

variable {G : Type*} [Group G] [TopologicalSpace G] (X : URep G)

abbrev toHilbRep : HilbRep G where
  V := X.Space
  ρ := (Module.End.toContinuousLinearMap (𝕜 := ℂ) X.Space).toMonoidHom.comp X.act
  continuous_ρ := by exact X.continuous_act

lemma toHilbRep_ρ (g : G) (x : X.Space) : X.toHilbRep.ρ g x = X.act g x := rfl

lemma unitary_toHilbRep : X.toHilbRep.Unitary := X.norm_act

end OAI.NumberTheory.Langlands.URep
