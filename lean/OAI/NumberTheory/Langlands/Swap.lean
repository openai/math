module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs

/-! # Quantitative swap property (Paper 7 wave-gaussian G1) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Rows C]

namespace Row.Iso

def four (A B D E : Row C) : Iso ((A * B) * (D * E)) ((A * D) * (B * E)) :=
  (mulAssoc ..).trans <|
    ((refl A).mul <| (mulAssoc ..).symm.trans <|
      ((mulComm B D).mul (.refl E)).trans (.mulAssoc ..)).trans (mulAssoc ..).symm

def swapLeft (A B : Row C) : Iso ((A * B) * (A * B)) ((A * B) * (A * B)) :=
  (four A B A B).trans <| ((mulComm A A).mul (.refl _)).trans (four A B A B).symm

end Row.Iso

namespace LMS

/-- Quantitative splitting test on centered points. -/
def Swap (S : LMS C) : Prop :=
  ∀ {A B} (x : S (A * B)), S.Centered x →
    ∃ (y : S A) (z : S B), S.Centered y ∧ S.Centered z ∧
      dist x (S.mul y z) ≤ dist (S.mul x x) (S.act (.swapLeft A B) (S.mul x x))

structure Stage.Stable {I : Type*} {n : I → ℝ} (U : Stage C n) : Prop where
  exactHeight : U.ht.Exact
  regular : U.ht.Regular
  gen : U.G.Swap
  loc (i) : (U.L i).Swap

end LMS
end OAI.NumberTheory.Langlands
