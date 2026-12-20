module

public import OAI.NumberTheory.RankCircuits.Spectrum.Action
public import OAI.LinearAlgebra.TensorProduct.Induction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum
open scoped TensorProduct Pointwise

namespace Widen

variable {S : Scene} {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
  (K : Type*) [CommRing K] (p : Action S C A) (F : Frame S)

def op (U : Set F.M) : K ⊗[ℤ] A →ₗ[K] K ⊗[ℤ] A :=
  ((p.e F U).restrictScalars ℤ).baseChange K

@[simp]
lemma op_tmul (U : Set F.M) (k : K) (a : A) :
    op K p F U (k ⊗ₜ a) = k ⊗ₜ p.e F U a :=
  LinearMap.baseChange_tmul ..

lemma times {U V W : Set F.M} (hu : IsCell U) (hv : IsCell V)
    (hw : IsCell W) (h : U + V ⊆ W) (a b) :
    op K p F W (op K p F U a * op K p F V b) =
      op K p F U a * op K p F V b := by
  induction a using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ ha hb => rw [map_add,add_mul,map_add,ha,hb]
  | tmul =>
    induction b using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ ha hb => rw [map_add,mul_add,map_add,ha,hb]
    | tmul =>
      rw [op_tmul,op_tmul,Algebra.TensorProduct.tmul_mul_tmul,op_tmul,
        p.mul F hu hv hw h (p.idempotent F hu _) (p.idempotent F hv _)]

lemma crossing {G : Frame S} {U V}
    (h : Tandem false F G U V) (a) :
    op K p G V (op K p F U a) = op K p F U a := by
  induction a using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | tmul => rw [op_tmul,op_tmul,p.cross h (p.idempotent F h.cell _)]

/-- Tensor over ℤ. -/
def action : Action S K (K ⊗[ℤ] A) where
  e := op K p
  univ F a := by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.univ]
  empty F a := by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.empty]
  cut F _ _ _ h a := by
    induction a using TensorProduct.inductionWithZero with
    | zero => simp
    | tmul => simp only [op_tmul, ← TensorProduct.tmul_add,p.cut F h]
    | add _ _ ha hb =>
      simp only [map_add]
      rw [add_add_add_comm,ha,hb]
  inter F _ _ hU hV a := by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.inter F hU hV]
  one F _ h h0 := by rw [Algebra.TensorProduct.one_def,op_tmul,p.one F h h0]
  one_zero F _ h h0 := by
    rw [Algebra.TensorProduct.one_def,op_tmul,p.one_zero F h h0,TensorProduct.tmul_zero]
  mul F _ _ _ hu hv hw h _ _ ha hb := by
    rw [← ha, ← hb]
    exact times K p F hu hv hw h _ _
  cross h _ ha := by
    rw [← ha]
    exact crossing K p _ h _

lemma tmul (U : Set F.M) (k : K) (a : A) :
    (action K p).e F U (k ⊗ₜ a) = k ⊗ₜ p.e F U a :=
  op_tmul ..

end Widen

end OAI.NumberTheory.RankCircuits.Sharp
