module

public import OAI.NumberTheory.Langlands.ArithPortBasic
public import OAI.NumberTheory.Langlands.Port.Tensor
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.Port.Pair
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Pairing cuts through ports -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B C D : R.Bundle}

theorem cut_mk (D : R.Bundle) (e : IsoA (A.inB ⊗ₒ D.inB) B.inB) (X : A.Cut) :
    (mk D.inB e).cut X = (R.gen.map e.hom).push (X.tensor (⊤ : D.Cut)) := by
  rw [Sb.tensor_top]
  exact cut_bmk (R.obj.iso e) X

theorem cut_tensor (p : BPort A C) (q : BPort B D) (X : A.Cut) (Y : B.Cut) :
    (p.tensor q).cut (X.tensor Y) = (p.cut X).tensor (q.cut Y) := by
  refine through_tensor (C := R.B) Bundle.Cut cut Sb.tensor (fun _ => ⊤)
    (fun e x => (R.gen.map e.hom).push x)
    (fun _ _ => Sb.top_tensor_top ..) ?_ ?_ ?_ ?_ ?_ cut_mk p q X Y
  · intro _ _; rw [IsoA.refl_hom, AF.map_aid, Mor.aid_push]
  · intro _ _ _ _ _ _; rw [IsoA.trans_hom, AF.map_seq, Mor.seq_push]
  · intro A B C D e f _ _
    have h : R.gen.map (e.tensor f).hom = R.gen.map e.hom ⊗ₐ R.gen.map f.hom :=
      Bundle.map_tensor A B C D e.hom f.hom
    rw [h]
    exact Sb.push_tensor ..
  · intro A B C _ _ _
    have h : R.gen.map (tAssoc A B C).hom = (tAssoc (R.gen A) (R.gen B) (R.gen C)).hom :=
      Bundle.map_tAssoc_hom A B C
    rw [h]
    exact Sb.assoc_push_tensor ..
  · intro A B _ _
    have h : R.gen.map (tBraid A B).hom = (tBraid (R.gen A) (R.gen B)).hom :=
      Bundle.map_tBraid_hom A B
    rw [h]
    exact Sb.braid_push_tensor ..

theorem cut_inl (B : R.Bundle) (X : A.Cut) :
    (inl A.inB B.inB).cut X = X.tensor (⊤ : B.Cut) := by
  rw [Sb.tensor_top]
  exact cut_binl _ _

theorem cut_inr (A : R.Bundle) (Y : B.Cut) :
    (inr A.inB B.inB).cut Y = (⊤ : A.Cut).tensor Y := by
  have h : R.gen.map (tBraid B.inB A.inB).hom = (tBraid B.gen A.gen).hom :=
    Bundle.map_tBraid_hom B A
  erw [inr, cut_mk, h]
  exact Sb.braid_push_tensor ..

theorem cut_pair (X : A.Cut) (Y : B.Cut) :
    X.tensor Y = (inl A.inB B.inB).cut X ⊓ (inr A.inB B.inB).cut Y := by
  rw [cut_inl, cut_inr, Sb.tensor_top, Sb.top_tensor]
  exact Sb.tensor_eq_inf ..

end OAI.NumberTheory.Langlands.Port
