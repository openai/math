module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LeafGo

/-!
# Tactic to compare recodings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

variable {R : Arith} [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}

lemma Link.symm_tensor (e : Link X Y) (f : Link Z W) :
    (e ⊗ᵢ f).symm = e.symm ⊗ᵢ f.symm := by cable

omit [NeutralTensor R] in
lemma Link.symm_refl : (refl X).symm = refl X := rfl

namespace Leaf
variable (p : Leaf T A X) (q : Leaf T B Y) (r : Leaf T C Z) (s : Leaf T D W)

def Spells (l : Link X Y) (e : A ≃ B) := p.go q e = l

namespace Spells

lemma atom (e : A ≃ B) : p.Spells q (p.go q e) e := rfl
lemma refl : p.Spells p (refl _) (.refl _) := go_refl p
lemma braid : (p ⊗ₚ q).Spells (q ⊗ₚ p) (braid ..) (.prodComm ..) := go_braid ..
lemma assoc : ((p ⊗ₚ q) ⊗ₚ r).Spells (p ⊗ₚ q ⊗ₚ r) (assoc ..) (.prodAssoc ..) := go_assoc ..
lemma unassoc :
    (p ⊗ₚ q ⊗ₚ r).Spells ((p ⊗ₚ q) ⊗ₚ r) (Link.assoc ..).symm
      (Equiv.prodAssoc ..).symm := by
  unfold Spells
  rw [go_symm, go_assoc]

lemma seq {e : A ≃ B} {f : B ≃ C} {u v} (hu : p.Spells q u e) (hv : q.Spells r v f) :
    p.Spells r (u ≫ᵢ v) (e.trans f) := by
  unfold Spells at *
  rw [go_trans p q, hu, hv]

lemma tensor {e : A ≃ B} {f : C ≃ D} {u v} (hu : p.Spells q u e) (hv : r.Spells s v f) :
    (p ⊗ₚ r).Spells (q ⊗ₚ s) (u ⊗ᵢ v) (e.prodCongr f) := by
  unfold Spells at *
  rw [go_prod, hu, hv]

lemma finish {e f : A ≃ B} {u v} (hu : p.Spells q u e) (hv : p.Spells q v f)
    (h : ∀ a, e a = f a) : u = v := by
  unfold Spells at *
  rw [← hu, ← hv, Equiv.ext h]

end Spells
end Leaf
namespace Reg

/-- On a link equality goal in the spelling language, reduces to equality of functions.
Supply leaf encoding the source. -/
scoped macro "spell " p:term:max : tactic =>
  `(tactic| (
    try simp only [before, after, swL, swR, weave, symm_seq_eq, symm_symm, symm_tensor,
                   symm_refl, braid_symm, ← Leaf.go_symm]
    apply Leaf.Spells.finish $p
    repeat first
      | with_reducible apply Leaf.Spells.atom
      | with_reducible apply Leaf.Spells.refl
      | with_reducible apply Leaf.Spells.seq
      | with_reducible apply Leaf.Spells.tensor
      | with_reducible apply Leaf.Spells.braid
      | with_reducible apply Leaf.Spells.assoc
      | with_reducible apply Leaf.Spells.unassoc
  ))

end Reg

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
