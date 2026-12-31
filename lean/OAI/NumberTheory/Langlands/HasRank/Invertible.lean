module

public import OAI.NumberTheory.Langlands.HasRank
public import Mathlib.RingTheory.PicardGroup
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.HasRankLinearMap

/-! # Lines are invertible modules -/

namespace OAI.NumberTheory.Langlands.HasRank

open TensorProduct

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma eval_surjective (h : HasRank R M 1) :
    Function.Surjective (contractLeft R M) := by
  have := h.projective
  rw [← LinearMap.range_eq_top]
  by_contra e
  obtain ⟨m,hm,r⟩ := Ideal.exists_le_maximal _ e
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have h' := h.tensor_left (R ⧸ m)
  have := h'.finite
  let f := ((Module.finBasisOfFinrankEq _ _ h'.finrank).equivFun.trans (.funUnique ..))
  obtain ⟨g,hg⟩ := Module.projective_lifting_property
    (Ideal.Quotient.mkₐ R m).toLinearMap
    ((f.toLinearMap.restrictScalars R).comp (TensorProduct.mk _ _ _ 1))
    Ideal.Quotient.mk_surjective
  have z : f.toLinearMap = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    have h0 : f.toLinearMap (1 ⊗ₜ[R] x) = 0 :=
      (LinearMap.congr_fun hg.symm x).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (r ⟨_,contractLeft_apply g x⟩))
    conv_lhs => rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, h0, smul_zero]
    rfl
  obtain ⟨x,hx⟩ := f.surjective 1
  exact one_ne_zero (hx.symm.trans (LinearMap.congr_fun z x))

public lemma invertible (h : HasRank R M 1) : Module.Invertible R M :=
  ⟨(h.dual.tensor h).injective_of_surjective (self R) h.eval_surjective, h.eval_surjective⟩

end OAI.NumberTheory.Langlands.HasRank
