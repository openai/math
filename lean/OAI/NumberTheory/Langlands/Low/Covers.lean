module

public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Battery cover for local windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {K : Ac}

/-- Any cut on a wire window is the image of a map from a wire of equal
length (after adjoining an auxiliary wire of length one). The map is an
entire FB arrow, though the image constraint is on just one window. -/
def Covers (F : AF K (FB C)) (r : K → ℝ) : Prop :=
  ∀ (d : ℝ) (X : K) (p : Sb (win d (F X))),
    ∃ Y E : K, r Y = r X ∧ r E = 1 ∧
      ∃ g : Mor (F Y) (F X ⊗ₒ F E),
        ((win d).map g).range = p.tensor (⊤ : Sb (win d (F E)))

end OAI.NumberTheory.Langlands.Low
