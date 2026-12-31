module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Press
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link

/-!
# Spelling links via equivalences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

variable {R : Arith} [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}

omit [NeutralTensor R] in
lemma Link.cancel_last (g : Link Y Z) {e f : Link X Y} (h : e ≫ᵢ g = f ≫ᵢ g) : e = f := by
  simpa only [assoc_seq, seq_symm, seq_refl] using congrArg (· ≫ᵢ g.symm) h

namespace Reg
scoped macro "pages " ps:ident,+  : tactic => do
  let ts ← ps.getElems.mapM fun p =>
    `(tactic| (let := Leaf.fin $p; let := Leaf.ne $p))
  `(tactic| ($ts:tactic*))
end Reg

namespace Leaf
variable (p : Leaf T A X) (q : Leaf T B Y) (r : Leaf T C Z) (s : Leaf T D W)

lemma go_into [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) :
    p.go q e ≫ᵢ q.into = p.into ≫ᵢ T.via e := by
  dsimp only [go]
  rw [assoc_seq, assoc_seq, symm_seq, seq_refl]

lemma go_refl : p.go p (.refl A) = refl _ := by
  pages p
  apply cancel_last p.into
  rw [go_into, T.refl, seq_refl, refl_seq]

lemma go_trans (e : A ≃ B) (f : B ≃ C) :
    p.go r (e.trans f) = p.go q e ≫ᵢ q.go r f := by
  pages p,q,r
  apply cancel_last r.into
  rw [go_into, T.trans, assoc_seq, go_into, ← assoc_seq (p.go ..), go_into, assoc_seq]

lemma go_symm (e : A ≃ B) : q.go p e.symm = (p.go q e).symm := by
  apply cancel_last (p.go q e)
  rw [← go_trans, Equiv.symm_trans_self, go_refl, symm_seq]

lemma into_prod [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    (p ⊗ₚ q).into = p.into ⊗ᵢ q.into ≫ᵢ T.stitch .. := rfl

lemma go_prod (e : A ≃ B) (f : C ≃ D) :
    (p ⊗ₚ r).go (q ⊗ₚ s) (e.prodCongr f) = p.go q e ⊗ᵢ r.go s f := by
  pages p,q,r,s
  apply cancel_last (q ⊗ₚ s).into
  rw [go_into, into_prod, assoc_seq, T.tensor, into_prod]
  trans ((p.into ≫ᵢ T.via e) ⊗ᵢ (r.into ≫ᵢ T.via f)) ≫ᵢ T.stitch ..
  · cable
  · rw [← go_into p q, ← go_into r s]
    cable

lemma go_braid : (p ⊗ₚ q).go (q ⊗ₚ p) (.prodComm ..) = braid .. := by
  pages p,q
  apply cancel_last (q ⊗ₚ p).into
  rw [go_into, into_prod, assoc_seq, T.comm, into_prod]
  cable

lemma into_assoc_left [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] :
    ((p ⊗ₚ q) ⊗ₚ r).into = ((p.into ⊗ᵢ q.into) ⊗ᵢ r.into) ≫ᵢ
      (T.stitch ..).after _ ≫ᵢ T.stitch .. := by
  rw [into_prod, into_prod]
  cable

lemma go_assoc : ((p ⊗ₚ q) ⊗ₚ r).go (p ⊗ₚ q ⊗ₚ r) (.prodAssoc ..) = assoc .. := by
  pages p,q,r
  apply cancel_last (p ⊗ₚ q ⊗ₚ r).into
  rw [go_into, into_assoc_left, assoc_seq, assoc_seq, T.assoc, into_prod, into_prod]
  cable

end Leaf
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
