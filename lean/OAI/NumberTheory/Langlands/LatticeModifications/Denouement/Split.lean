module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs

/-!
# Complementary script formulae
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement


/-- Two tiles whose sum is a positive top, with one formula per tile. -/
def Split (d : Desk) (s : d.Script) : Prop :=
  ∃ e f, ∃ k : ℕ, 0 < k ∧ e + f = k • d.top ∧
    (∃ a, d.Formula s [e] a) ∧ (∃ a, d.Formula s [f] a)

lemma Split.of_one {d : Desk} {s : d.Script} {e f a b}
    (t : e + f = d.top) (l : d.Formula s [e] a) (r : d.Formula s [f] b) :
    Split d s :=
  ⟨_,_,1,Nat.one_pos,t.trans (one_smul ℕ _).symm,⟨_,l⟩,⟨_,r⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
