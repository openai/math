module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import OAI.NumberTheory.Langlands.Hyper.Signed
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensoring complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open scoped TensorProduct

variable {k : Type} [Field k]

section Obj

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace Grade

variable (g : Grade k V) (h : Grade k W)

@[elab_as_elim] lemma tensor_induction {P : V ⊗[k] W → Prop} (x : V ⊗[k] W)
    (tmul : ∀ i j v w, g.Homog i v → h.Homog j w → P (v ⊗ₜ w))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  induction x with
  | tmul v w =>
    induction v using g.induction with
    | homog i v hv =>
      induction w using h.induction with
      | homog j w hw => exact tmul _ _ _ _ hv hw
      | add _ _ hx hy => rw [TensorProduct.tmul_add]; exact add _ _ hx hy
    | add _ _ hx hy => rw [TensorProduct.add_tmul]; exact add _ _ hx hy
  | add => apply add <;> assumption

variable {g h} {v : V} {w : W} {i j : ℤ}

lemma weight_tensor (hv : g.Homog i v) (hw : h.Homog j w) :
    Weight (fun t => TensorProduct.map (g.scale t) (h.scale t)) (i+j) (v ⊗ₜ w) := by
  intro t
  rw [TensorProduct.map_tmul,hv,hw,zpow_add₀ t.ne_zero,mul_smul,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul]

def tensor (g : Grade k V) (h : Grade k W) : Grade k (V ⊗[k] W) where

  scale t := TensorProduct.map (g.scale t) (h.scale t)
  spanning _ hom add x := tensor_induction g h x
    (fun _ _ _ _ hv hw => hom _ _ (weight_tensor hv hw)) add

lemma Homog.tmul (hv : g.Homog i v) (hw : h.Homog j w) :
    (g.tensor h).Homog (i+j) (v ⊗ₜ w) := weight_tensor hv hw

variable (g h)

lemma scale_tmul (t) (v w) :
    (g.tensor h).scale t (v ⊗ₜ w) = g.scale t v ⊗ₜ h.scale t w :=
  TensorProduct.map_tmul ..

end Grade

namespace DG

variable (g : DG k V) (h : DG k W)

lemma scale_d (t) (v) : g.scale t (g.d v) = (t : k) • g.d (g.scale t v) := by
  rw [g.degree_d,zpow_one]

lemma bend_d (i) (v) : g.bend i (g.d v) = sgn k i • g.d (g.bend i v) := by
  rw [g.degree_d.bend,mul_one]

lemma par_d (v) : g.par (g.d v) = -g.d (g.par v) := by
  rw [g.bend_d,sgn_one,neg_one_smul]

def tensorD : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map g.d .id + TensorProduct.map g.par h.d

lemma tensorD_tmul (v w) :
    g.tensorD h (v ⊗ₜ w) = g.d v ⊗ₜ w + g.par v ⊗ₜ h.d w := by simp [tensorD]

abbrev tensor : DG k (V ⊗[k] W) where
  toGrade := g.toGrade.tensor h.toGrade
  d := g.tensorD h
  degree_d := by
    intro t x
    induction x with
    | tmul v w =>
      rw [tensorD_tmul,map_add,Grade.scale_tmul,Grade.scale_tmul,Grade.scale_tmul,
        tensorD_tmul,scale_d,scale_d,Grade.scale_bend,zpow_one,
        ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_add]
    | add _ _ hx hy => simp only [map_add,hx,hy,smul_add]
  dd := by
    intro x
    induction x with
    | tmul v w =>
      rw [tensorD_tmul,map_add,tensorD_tmul,tensorD_tmul,par_d]
      simp [TensorProduct.neg_tmul]
    | add _ _ hx hy => simp only [map_add,hx,hy,add_zero]

lemma d_tmul (v w) :
    (g.tensor h).d (v ⊗ₜ w) = g.d v ⊗ₜ w + g.par v ⊗ₜ h.d w := g.tensorD_tmul ..

end DG
end Obj

open CategoryTheory
variable {C : Type 1} [SmallCategory C]

namespace Sys

abbrev tensor (P Q : Sys k C) : Sys k C where
  obj X := P.obj X ⊗[k] Q.obj X
  res f := TensorProduct.map (P.res f) (Q.res f)
  res_id X := by simp
  res_comp f g x := by
    induction x with
    | tmul => simp
    | add _ _ hx hy => simp only [map_add,hx,hy]

lemma res_tmul (P Q : Sys k C) {X Y} (f : X ⟶ Y) (v w) :
    (P.tensor Q).res f (v ⊗ₜ w) = P.res f v ⊗ₜ Q.res f w := TensorProduct.map_tmul ..

end Sys

namespace Coeff

variable (V W : Coeff k C)

lemma bend_res {X Y} (f : X ⟶ Y) (i) (v) :
    (V.dg X).bend i (V.res f v) = V.res f ((V.dg Y).bend i v) :=
  (V.degree_res f).eq _ _

abbrev tensor : Coeff k C where
  toSys := V.toSys.tensor W.toSys
  dg X := (V.dg X).tensor (W.dg X)
  degree_res f := by
    apply Grade.degree_zero_iff.mpr
    intro t x
    induction x using TensorProduct.inductionOn with
    | tmul =>
      rw [Sys.res_tmul, Grade.scale_tmul, Grade.scale_tmul, Sys.res_tmul,
        (V.degree_res f).eq,(W.degree_res f).eq]
    | add _ _ hx hy => simp only [map_add,hx,hy]
  d_res f x := by
    induction x using TensorProduct.inductionOn with
    | tmul =>
      rw [Sys.res_tmul,DG.d_tmul,DG.d_tmul,map_add,Sys.res_tmul,Sys.res_tmul,
        V.d_res,W.d_res,V.bend_res]
    | add _ _ hx hy => simp only [map_add,hx,hy]

lemma res_tmul {X Y} (f : X ⟶ Y) (v w) :
    (V.tensor W).res f (v ⊗ₜ w) = V.res f v ⊗ₜ W.res f w := TensorProduct.map_tmul ..

lemma scale_tmul (X t v w) :
    ((V.tensor W).dg X).scale t (v ⊗ₜ w) =
      (V.dg X).scale t v ⊗ₜ (W.dg X).scale t w := Grade.scale_tmul ..

lemma bend_tmul (X i v w) :
    ((V.tensor W).dg X).bend i (v ⊗ₜ w) =
      (V.dg X).bend i v ⊗ₜ (W.dg X).bend i w := scale_tmul ..

lemma d_tmul (X v w) :
    ((V.tensor W).dg X).d (v ⊗ₜ w) =
      (V.dg X).d v ⊗ₜ w + (V.dg X).par v ⊗ₜ (W.dg X).d w := DG.d_tmul ..

end Coeff

namespace Cycle

variable {U V W A B : Coeff k C} {m n : ℤ}

lemma bend (f : Cycle V W 0) (X i x) :
    (W.dg X).bend i (f.app X x) = f.app X ((V.dg X).bend i x) :=
  (f.degree X).eq _ _

/-- Construct a cycle out of a tensor, checking identities on pure tensors. -/
def ofTensor (f : ∀ X, V.obj X ⊗[k] W.obj X →ₗ[k] A.obj X)
    (nat : ∀ {X Y} (u : X ⟶ Y) v w, A.res u (f Y (v ⊗ₜ w)) =
      f X (V.res u v ⊗ₜ W.res u w))
    (gr : ∀ X t v w, (A.dg X).scale t (f X (v ⊗ₜ w)) =
      (t:k)^m • f X ((V.dg X).scale t v ⊗ₜ (W.dg X).scale t w))
    (diff : ∀ X v w, (A.dg X).d (f X (v ⊗ₜ w)) =
      f X ((V.dg X).d v ⊗ₜ w) + f X ((V.dg X).par v ⊗ₜ (W.dg X).d w)) :
    Cycle (V.tensor W) A m :=
  mk f
    (fun _ x => by
      induction x using TensorProduct.inductionOn with
      | tmul => rw [nat,Coeff.res_tmul]
      | add _ _ hx hy => simp only [map_add,hx,hy])
    (fun _ _ x => by
      induction x using TensorProduct.inductionOn with
      | tmul => rw [gr,Coeff.scale_tmul]
      | add _ _ hx hy => simp only [map_add,hx,hy,smul_add])
    (fun _ x => by
      induction x using TensorProduct.inductionOn with
      | tmul => rw [diff,Coeff.d_tmul,map_add]
      | add _ _ hx hy => simp only [map_add,hx,hy])

def tensor (f : Cycle V A m) (g : Cycle W B n) :
    Cycle (V.tensor W) (A.tensor B) (m+n) :=
  ofTensor (fun X => TensorProduct.map (f.app X) (g.app X ∘ₗ (W.dg X).bend m))
    (fun _ _ _ => by
      simp only [TensorProduct.map_tmul,LinearMap.comp_apply,
        f.natural,g.natural,W.bend_res])
    (fun _ t _ _ => by
      simp only [TensorProduct.map_tmul,LinearMap.comp_apply]
      rw [Coeff.scale_tmul,f.degree,g.degree,zpow_add₀ t.ne_zero,mul_smul,
        Grade.scale_bend,← TensorProduct.smul_tmul',TensorProduct.tmul_smul])
    (fun X _ _ => by
      simp only [TensorProduct.map_tmul,LinearMap.comp_apply]
      rw [Coeff.d_tmul,f.comm,g.comm,(f.degree X).par,DG.bend_d,map_smul,
        ← TensorProduct.smul_tmul',TensorProduct.tmul_smul])

lemma tensor_tmul (f : Cycle V A m) (g : Cycle W B n) (X v w) :
    (f.tensor g).app X (v ⊗ₜ w) = f.app X v ⊗ₜ g.app X ((W.dg X).bend m w) :=
  TensorProduct.map_tmul ..

lemma tensor_zero_tmul (f : Cycle V A 0) (g : Cycle W B n) (X v w) :
    (f.tensor g).app X (v ⊗ₜ w) = f.app X v ⊗ₜ g.app X w := by
  rw [tensor_tmul,Grade.bend_zero,LinearMap.id_apply]

lemma tensor_ext {f g : Cycle (V.tensor W) A m}
    (h : ∀ X v w, f.app X (v ⊗ₜ w) = g.app X (v ⊗ₜ w)) : f = g := by
  apply Cycle.ext
  intro X x
  induction x using TensorProduct.inductionOn with
  | tmul => exact h ..
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

def tensorLinear : Cycle V A m →ₗ[k] Cycle W B n →ₗ[k] Cycle (V.tensor W) (A.tensor B) (m+n) :=
  LinearMap.mk₂ k tensor
    (fun _ _ _ => tensor_ext fun _ _ _ => by
      rw [add_app,LinearMap.add_apply,tensor_tmul,tensor_tmul,tensor_tmul,add_app,
        LinearMap.add_apply,TensorProduct.add_tmul])
    (fun _ _ _ => tensor_ext fun _ _ _ => by
      rw [smul_app,LinearMap.smul_apply,tensor_tmul,tensor_tmul,smul_app,
        LinearMap.smul_apply,TensorProduct.smul_tmul'])
    (fun _ _ _ => tensor_ext fun _ _ _ => by
      rw [add_app,LinearMap.add_apply,tensor_tmul,tensor_tmul,tensor_tmul,add_app,
        LinearMap.add_apply,TensorProduct.tmul_add])
    (fun _ _ _ => tensor_ext fun _ _ _ => by
      rw [smul_app,LinearMap.smul_apply,tensor_tmul,tensor_tmul,smul_app,
        LinearMap.smul_apply,TensorProduct.tmul_smul])

end Cycle
end OAI.NumberTheory.Langlands.Hyper
