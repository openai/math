module

public import OAI.NumberTheory.Langlands.Hyper.TensorRes
public import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Canonical refinements for tensor resolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

open scoped TensorProduct

namespace Res

variable (R : Res J L) (S T : ScalarRes k J)

abbrev unit (k : Type) [Field k] (J : GrothendieckTopology C) : ScalarRes k J := trivial J _

def insert : R.Map (R.tensor (unit k J)) where
  hom := Cycle.mk (fun _ => (TensorProduct.mk k _ _).flip (.up 1))
    (fun _ _ => by simp only [TensorProduct.mk_apply,LinearMap.flip_apply]
                   rw [TensorProduct.map_tmul]; rfl)
    (fun X => Grade.degree_zero_iff.mpr fun t x => by
      rw [LinearMap.flip_apply,TensorProduct.mk_apply,Coeff.scale_tmul]
      have e : ((unit k J).dg X).scale t = .id := Grade.pure_zero_scale t
      rw [e]; rfl)
    (fun X _ => by
      rw [LinearMap.flip_apply,TensorProduct.mk_apply,Coeff.d_tmul]
      rw [show ((unit k J).dg X).d _ = 0 from rfl,TensorProduct.tmul_zero,add_zero]
      rfl)
  over X x := by
    change ((R.tensor (unit k J)).ε.app X) (x ⊗ₜ .up 1) = _
    rw [ε_tmul]
    exact one_smul k _

lemma insert_app (X x) : R.insert.hom.app X x = x ⊗ₜ .up 1 := rfl


@[elab_as_elim]
lemma triple_induction {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {P : (U ⊗[k] V) ⊗[k] W → Prop} (x)
    (tmul : ∀ u v w, P ((u ⊗ₜ v) ⊗ₜ w))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  have zero : P 0 := by simpa using tmul 0 0 0
  induction x with
  | tmul x w =>
    induction x with
    | tmul => exact tmul ..
    | add _ _ hx hy => rw [TensorProduct.add_tmul]; exact add _ _ hx hy
  | add _ _ hx hy => exact add _ _ hx hy

def assocCycle :
    Cycle ((R.tensor S).tensor T).toCoeff (R.tensor (S.tensor T)).toCoeff 0 :=
  Cycle.mk (fun _ => (TensorProduct.assoc k _ _ _).toLinearMap)
    (fun _ x => by
      induction x using triple_induction with
      | tmul =>
        rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe]
        rw [Coeff.res_tmul,Coeff.res_tmul,TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul,Coeff.res_tmul,Coeff.res_tmul]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])
    (fun _ => Grade.degree_zero_iff.mpr fun _ x => by
      induction x using triple_induction with
      | tmul =>
        rw [LinearEquiv.coe_coe]
        rw [Coeff.scale_tmul,Coeff.scale_tmul,TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul,Coeff.scale_tmul,Coeff.scale_tmul]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])
    (fun _ x => by
      induction x using triple_induction with
      | tmul =>
        rw [LinearEquiv.coe_coe]
        rw [Coeff.d_tmul,Coeff.d_tmul,Coeff.bend_tmul,TensorProduct.add_tmul,
          map_add,map_add]
        rw [TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul,Coeff.d_tmul,Coeff.d_tmul,TensorProduct.tmul_add,add_assoc]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])

lemma assocCycle_tmul (X u v w) :
    (assocCycle R S T).app X ((u ⊗ₜ v) ⊗ₜ w) = u ⊗ₜ (v ⊗ₜ w) :=
  TensorProduct.assoc_tmul ..

def assoc : ((R.tensor S).tensor T).Map (R.tensor (S.tensor T)) where
  hom := assocCycle R S T
  over _ x := by
    induction x using triple_induction with
    | tmul => rw [assocCycle_tmul,ε_tmul,ε_tmul,ε_tmul,eval_tmul,mul_comm,mul_smul]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma assoc_tmul (X u v w) :
    (assoc R S T).hom.app X ((u ⊗ₜ v) ⊗ₜ w) = u ⊗ₜ (v ⊗ₜ w) := assocCycle_tmul ..

end Res

variable [CharZero k]

namespace Grade

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (g : Grade k V) (h : Grade k W)

def braid : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  TensorProduct.lift (g.assemble fun i =>
    ((TensorProduct.mk k W V ∘ₗ h.bend i).flip ∘ₗ (g.piece i).subtype))

variable {g h}

lemma braid_tmul {i v} (hv : g.Homog i v) (w) :
    g.braid h (v ⊗ₜ w) = h.bend i w ⊗ₜ v := by
  rw [braid,TensorProduct.lift.tmul,hv.assemble]
  rfl

end Grade

namespace Cycle

def braid (V W : Coeff k C) : Cycle (V.tensor W) (W.tensor V) 0 :=
  mk (fun X => (V.gr X).braid (W.gr X))
    (fun {X Y} f x => by
      induction x using (V.gr Y).tensor_induction (W.gr Y) with
      | tmul _ _ _ _ hv _ =>
        rw [Coeff.res_tmul,Grade.braid_tmul hv,
          Grade.braid_tmul ((V.degree_res f).pres hv),Coeff.res_tmul,W.bend_res]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])
    (fun X => Grade.degree_zero_iff.mpr fun t x => by
      induction x using (V.gr X).tensor_induction (W.gr X) with
      | tmul _ _ _ _ hv _ =>
        rw [Coeff.scale_tmul,Grade.braid_tmul hv,
          Grade.braid_tmul ((Grade.degree_scale _ t).pres hv),Coeff.scale_tmul,
          Grade.scale_bend]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])
    (fun X x => by
      induction x using (V.gr X).tensor_induction (W.gr X) with
      | tmul i _ v w hv _ =>
        rw [Coeff.d_tmul,map_add,Grade.braid_tmul hv,Coeff.d_tmul,
          Grade.braid_tmul ((V.dg X).degree_d.homog hv),
          Grade.braid_tmul ((Grade.degree_bend _ 1).pres hv)]
        rw [hv.par,DG.bend_d,TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul',Grade.sgn_sgn,add_comm i 1,Grade.bend_add,add_comm]
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])

lemma braid_tmul (V W : Coeff k C) {X i v} (hv : (V.dg X).Homog i v) (w) :
    (braid V W).app X (v ⊗ₜ w) = (W.dg X).bend i w ⊗ₜ v := Grade.braid_tmul hv w

end Cycle

namespace Res

variable (R S : ScalarRes k J)

def braid : (tensor R S).Map (tensor S R) where
  hom := Cycle.braid _ _
  over X x := by
    suffices (tensor S R).eval X ((Cycle.braid R.toCoeff S.toCoeff).app X x) =
      (tensor R S).eval X x from ULift.ext _ _ this
    induction x using (R.gr X).tensor_induction (S.gr X) with
    | tmul _ _ _ _ hv _ =>
      rw [Cycle.braid_tmul _ _ hv,eval_tmul,eval_tmul,Grade.bend,eval_scale,mul_comm]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma braid_tmul {X i v} (hv : (R.dg X).Homog i v) (w) :
    (braid R S).hom.app X (v ⊗ₜ w) = (S.dg X).bend i w ⊗ₜ v :=
  Cycle.braid_tmul _ _ hv w

end Res
end OAI.NumberTheory.Langlands.Hyper
