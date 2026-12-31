module

public import OAI.NumberTheory.Langlands.Hyper.Tensor
public import OAI.NumberTheory.Langlands.Hyper.Res
public import OAI.NumberTheory.Langlands.Hyper.Unit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel

/-!
# Tensoring local resolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open scoped TensorProduct

variable {k : Type} [Field k]

namespace DG

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (g : DG k V) (h : DG k W)

lemma contract : ∃ p s : V →ₗ[k] V,
    (∀ x, g.d (p x) = 0) ∧ (∀ x, p (g.d x) = 0) ∧
      (∀ x, g.d (s x) + s (g.d x) + p x = x) := by
  obtain ⟨l,hl⟩ := g.d.rangeRestrict.exists_rightInverse_of_surjective g.d.range_rangeRestrict
  obtain ⟨s,hs⟩ := l.exists_extend
  have eq (x) : g.d (s (g.d x)) = g.d x := by
    let y := g.d.rangeRestrict x
    change g.d (s y) = _
    rw [show s y = _ from LinearMap.congr_fun hs y]
    exact congrArg Subtype.val (LinearMap.congr_fun hl y)
  refine ⟨.id - (g.d ∘ₗ s + s ∘ₗ g.d),s, ?_, ?_, ?_⟩
  all_goals intro x; simp [eq]

lemma closed_tensor {P : V ⊗[k] W → Prop} (x) (hd : (g.tensor h).d x = 0)
    (tmul : ∀ v w, g.d v = 0 → h.d w = 0 → P (v ⊗ₜ w))
    (exact : ∀ y, P ((g.tensor h).d y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨p,s,dp,-,ep⟩ := g.contract
  obtain ⟨q,t,dq,qd,eq⟩ := h.contract

  let L := TensorProduct.map s q + TensorProduct.map g.par t
  have decomp y :
      (g.tensor h).d (L y) + L ((g.tensor h).d y) + TensorProduct.map p q y = y := by
    induction y with
    | tmul v w =>
      simp only [L,LinearMap.add_apply,tensorD_tmul,map_add,TensorProduct.map_tmul,
        dq,qd,TensorProduct.tmul_zero,add_zero,par_d,Grade.bend_bend,
        TensorProduct.neg_tmul]
      calc
        _ = (g.d (s v) + s (g.d v) + p v) ⊗ₜ q w + v ⊗ₜ (h.d (t w) + t (h.d w)) := by
          simp only [TensorProduct.add_tmul,TensorProduct.tmul_add]
          abel
        _ = _ := by rw [ep,add_comm,← TensorProduct.tmul_add,eq]
    | add _ _ hx hy =>
      simp only [map_add]
      rw [add_add_add_comm ((g.tensorD h) _),add_add_add_comm,hx,hy]
  have := decomp x
  rw [hd,map_zero,add_zero] at this
  rw [← this]
  apply add _ _ (exact _)
  clear hd this
  induction x with
  | tmul => rw [TensorProduct.map_tmul]; exact tmul _ _ (dp _) (dq _)
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

end DG

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} {L : Sys k C}

abbrev ScalarRes (k : Type) [Field k] (J : GrothendieckTopology C) := Res J (scalars k C)

namespace Res

variable (R : Res J L) (S : ScalarRes k J) {X : C}

def eval (X) : S.obj X →ₗ[k] k := ULift.moduleEquiv.toLinearMap ∘ₗ S.ε.app X

lemma eval_d (x : S.obj X) : S.eval X ((S.dg X).d x) = 0 :=
  congrArg ULift.down (S.ε_d x)

lemma eval_res {Y} (f : Y ⟶ X) (x) : S.eval Y (S.res f x) = S.eval X x :=
  congrArg ULift.down (S.ε_res f x)

lemma eval_scale (t) (x : S.obj X) : S.eval X ((S.dg X).scale t x) = S.eval X x := by
  change (S.ε.app X _).down = _
  rw [← (S.ε.degree X).eq]
  change ((((t : k) ^ (0 : ℤ)) • S.ε.app X x)).down = _
  rw [zpow_zero,one_smul]
  rfl

def cap : Cycle (R.toCoeff.tensor S.toCoeff) R.toCoeff 0 :=
  Cycle.ofTensor (fun X => TensorProduct.lift ((LinearMap.lsmul k (R.obj X) ∘ₗ S.eval X).flip))
    (fun _ _ _ => by simp [eval_res])
    (fun _ _ _ _ => by simp [eval_scale])
    (fun _ _ _ => by simp [eval_d])

lemma cap_app (v w) : (cap R S).app X (v ⊗ₜ w) = S.eval X w • v :=
  TensorProduct.lift.tmul' ..

lemma cap_homology
    (a : S.obj X) (da : (S.dg X).d a = 0) (ea : S.eval X a = 1)
    (x) (dx : ((R.toCoeff.tensor S.toCoeff).dg X).d x = 0) :
    Loc J fun Y f => ∃ y,
      ((R.toCoeff.tensor S.toCoeff).dg Y).d y =
        (R.toCoeff.tensor S.toCoeff).res f (x - (cap R S).app X x ⊗ₜ a) := by
  refine DG.closed_tensor (R.dg X) (S.dg X) (P := fun x =>
    Loc J fun Y f => ∃ y,
      ((R.toCoeff.tensor S.toCoeff).dg Y).d y =
        (R.toCoeff.tensor S.toCoeff).res f (x - (cap R S).app X x ⊗ₜ a)) x dx ?_ ?_ ?_
  · intro v w dv dw
    have de : S.eval X (w - S.eval X w • a) = 0 := by simp [ea]
    refine (S.acyclic (w - S.eval X w • a) (by simp [da,dw]) (ULift.ext _ _ de)).mono ?_
    rintro Y f ⟨b,db⟩
    refine ⟨(R.dg Y).par (R.res f v) ⊗ₜ b, ?_⟩
    have dv' : (R.dg Y).d ((R.dg Y).par (R.res f v)) = 0 := by
      rw [← neg_eq_zero, ← DG.par_d, R.d_res,dv,map_zero,map_zero]
    rw [Coeff.d_tmul,dv',TensorProduct.zero_tmul,zero_add,Grade.bend_bend,db,
      cap_app,TensorProduct.smul_tmul, ← TensorProduct.tmul_sub, Coeff.res_tmul]
  · intro y
    refine Loc.all fun _ f => ⟨(R.toCoeff.tensor S.toCoeff).res f
      (y - (cap R S).app X y ⊗ₜ a), ?_⟩
    rw [Coeff.d_res,map_sub,Coeff.d_tmul,(cap R S).comm,da,TensorProduct.tmul_zero,add_zero]
  · intro x y hx hy
    refine (hx.and hy).mono ?_
    rintro Y f ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨u+v, by
      rw [map_add,hu,hv, ← map_add,map_add ((cap R S).app X),
        TensorProduct.add_tmul,add_sub_add_comm]⟩

lemma lift_one (X : C) : Loc J fun Y (_ : Y ⟶ X) =>
    ∃ y, (S.dg Y).d y = 0 ∧ S.eval Y y = 1 :=
  (S.surj (.up 1)).mono fun _ _ ⟨y,dy,ey⟩ => ⟨y,dy,congrArg ULift.down ey⟩

abbrev tensor : Res J L where
  toCoeff := R.toCoeff.tensor S.toCoeff
  ε := R.ε.pre (R.cap S)
  surj x := by
    refine ((R.surj x).and (S.lift_one _)).mono ?_
    rintro Y f ⟨⟨v,dv,ev⟩,⟨a,da,ea⟩⟩
    exact ⟨v ⊗ₜ a, by rw [Coeff.d_tmul,dv,da]; simp, by
      rw [Cycle.pre_app,LinearMap.comp_apply,cap_app,ea,one_smul,ev]⟩
  acyclic {X} x dx ex := by
    let T := R.toCoeff.tensor S.toCoeff
    refine ((R.acyclic ((cap R S).app X x) (by rw [Cycle.comm, dx,map_zero]) ex).and
      (S.lift_one _)).bind ?_
    rintro Y f ⟨⟨w,dw⟩,⟨a,da,ea⟩⟩
    refine (R.cap_homology S a da ea (T.res f x) (by rw [Coeff.d_res,dx,map_zero])).mono ?_
    rintro Z g ⟨z,dz⟩
    refine ⟨z + T.res g (w ⊗ₜ a), ?_⟩
    rw [map_add,dz,T.d_res,← map_add,Coeff.d_tmul,dw,(cap R S).natural,
      da,TensorProduct.tmul_zero,add_zero,sub_add_cancel,T.res_comp]

lemma ε_tmul (v w) : (R.tensor S).ε.app X (v ⊗ₜ w) = S.eval X w • R.ε.app X v := by
  change R.ε.app X ((cap R S).app X _) = _
  rw [cap_app,map_smul]

lemma eval_tmul (R : ScalarRes k J) (v w) :
    (R.tensor S).eval X (v ⊗ₜ w) = R.eval X v * S.eval X w := by
  rw [mul_comm]
  exact congrArg ULift.down (ε_tmul R S (X:=X) v w)

lemma Map.eval {S S' : ScalarRes k J} (a : S'.Map S) (x) :
    S.eval X (a.hom.app X x) = S'.eval X x :=
  congrArg ULift.down (a.over X x)

variable {R S}

def Map.tensor {R' : Res J L} {S' : ScalarRes k J} (a : R'.Map R) (b : S'.Map S) :
    (R'.tensor S').Map (R.tensor S) where
  hom := (a.hom.tensor b.hom).cast (add_zero _)
  over X x := by
    rw [← zero_add x, map_add, map_add, map_add]
    refine congrArg₂ (· + ·) (by simp) ?_
    induction x using TensorProduct.inductionOn with
    | tmul => rw [Cycle.cast_app,Cycle.tensor_zero_tmul,ε_tmul,ε_tmul,a.over,b.eval]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

end Res
end OAI.NumberTheory.Langlands.Hyper
