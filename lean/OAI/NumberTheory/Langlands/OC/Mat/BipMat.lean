module

public import OAI.NumberTheory.Langlands.OC.MatExtra

/-!
# Matrix identities for coordinate biproducts
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Mat

variable {s : Scale} {X Y Z : Space s} {R : Type} [Semiring R]

private lemma bip_seq_ofFn (f : ∀ i, X.basis i → Y.basis i) (M : Mat Y Z R)
    (i z x) : (ofFn f).seq M i z x = M i z (f i x) := by
  classical
  simp [seq_apply,Matrix.mul_apply,ofFn_apply,mul_ite]

lemma bip_inl_fst : (inl (R := R) X Y).seq (fst X Y) = id X := by
  classical
  apply Mat.ext
  intro i x y
  simp [fst,inl,bip_seq_ofFn,transpose_apply,ofFn_apply,id,eq_comm (a := x)]

lemma bip_inr_snd : (inr (R := R) X Y).seq (snd X Y) = id Y := by
  classical
  apply Mat.ext
  intro i x y
  simp [snd,inr,bip_seq_ofFn,transpose_apply,ofFn_apply,id,eq_comm (a := x)]

lemma bip_inl_snd : (inl (R := R) X Y).seq (snd X Y) = 0 := by
  apply Mat.ext
  intro i x y
  simp [snd,inr,inl,bip_seq_ofFn,transpose_apply,ofFn_apply]

lemma bip_inr_fst : (inr (R := R) X Y).seq (fst X Y) = 0 := by
  apply Mat.ext
  intro i x y
  simp [fst,inr,inl,bip_seq_ofFn,transpose_apply,ofFn_apply]

lemma bip_sum_id :
    (fst (R := R) X Y).seq (inl X Y) + (snd X Y).seq (inr X Y) = id _ := by
  classical
  apply Mat.ext
  rintro i (x|x) (y|y) <;>
    simp [fst,snd,inr,inl,seq_apply,Matrix.mul_apply,transpose_apply,ofFn_apply,
      mul_ite,id]

end Mat

end OAI.NumberTheory.Langlands.OC
