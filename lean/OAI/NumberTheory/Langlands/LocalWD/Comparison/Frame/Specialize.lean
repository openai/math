module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame.PeriodAlgebra

/-!
# Specializing frames
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame

open Module
open scoped TensorProduct Kronecker

variable {k Γ W S : Type} [Field k] [CharZero k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {C : Comparison k Γ W S}

variable {R : Subalgebra k C.L}
  {X X' : FRep k Γ} {D D' : WD k W}
  {F : C.Frame X D} {F' : C.Frame X' D'}
  (h : F.Contained R) (h' : F'.Contained R)

def lift (h : F.Contained R) : Matrix F.m F.n R :=
  Matrix.of (fun i j => ⟨_,h.1 i j⟩)

private theorem include_lift : (lift h).map R.val = F.forward := rfl

theorem inv_lift : MatInv (lift h) := by
  let Z : Matrix F.n F.m R := Matrix.of (fun i j => ⟨_,h.2 i j⟩)
  have e : Z.map R.val = F.backward := rfl
  have i : Function.Injective R.val := Subtype.val_injective
  refine ⟨Z,Matrix.map_injective i ?_,Matrix.map_injective i ?_⟩
  · beta_reduce
    rw [Matrix.map_mul,include_lift,e,map_one_mat,forward_backward]
  · beta_reduce
    rw [Matrix.map_mul,include_lift,e,map_one_mat,backward_forward]

variable (t : R →ₐ[k] k)

def spec (h : F.Contained R) (t : R →ₐ[k] k) : D ≃ₗ[k] X :=
  let g := (inv_lift h).map t
  .ofLinearMap (Matrix.toLin F.c F.b ((lift h).map t))
    (Matrix.toLin F.b F.c g.inv)
    (by rw [← Matrix.toLin_mul, g.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, g.inv_mul, Matrix.toLin_one])

theorem mat_spec :
    mat k F.c F.b (spec h t).toLinearMap = (lift h).map t :=
  LinearMap.toMatrix_toLin ..

theorem spec_natural (f : X.Hom X') (x : D) :
    spec h' t ((F.map F' f) x) = f (spec h t x) := by
  suffices (spec h' t).toLinearMap ∘ₗ (F.map F' f).toLinearMap =
      f.toLinearMap ∘ₗ (spec h t).toLinearMap from LinearMap.congr_fun this x
  have e :
      lift h' * mat R F.c F'.c (F.map F' f).toLinearMap =
        mat R F.b F'.b f.toLinearMap * lift h := by
    apply Matrix.map_injective (show Function.Injective R.val from Subtype.val_injective)
    beta_reduce
    rw [Matrix.map_mul,Matrix.map_mul,map_mat,map_mat,include_lift,include_lift,natural_forward]
  apply mat_injective (R := k) (b := F.c) (c := F'.b)
  rw [mat_comp F'.c,mat_comp F.b,mat_spec,mat_spec]
  simpa only [Matrix.map_mul, map_mat] using congrArg (·.map t) e

theorem spec_tensor (x : D) (y : D') :
    spec (h.tensor h') t (x ⊗ₜ[k] y) = spec h t x ⊗ₜ[k] spec h' t y := by
  have l : lift (h.tensor h') = lift h ⊗ₖ lift h' := by
    refine Matrix.ext (fun i j => Subtype.ext ?_)
    exact map_mul C.eps _ _
  have e : (spec (h.tensor h') t).toLinearMap =
      TensorProduct.map (spec h t).toLinearMap (spec h' t).toLinearMap := by
    apply mat_injective (R := k) (b := (F.tensor F').c) (c := (F.tensor F').b)
    rw [mat_spec, l]
    change ((lift h) ⊗ₖ lift h').map t =
      mat k (F.c.tensorProduct F'.c) (F.b.tensorProduct F'.b)
        (TensorProduct.map (spec h t).toLinearMap (spec h' t).toLinearMap)
    rw [map_kron,mat_tensor,mat_spec,mat_spec]
  exact (LinearMap.congr_fun e _).trans (TensorProduct.map_tmul ..)

open Filter

def Smooth (C : Comparison k Γ W S) (X : FRep k Γ) : Prop :=
  ∀ᶠ j in C.small, X.ρ (C.τ j) = 1

variable (hs : Smooth C X) (F)
include hs

private theorem rigid (i : F.m) (j : F.n) :
    C.d (F.Y i j) = 0 ∧ (∀ w, C.s w (F.Y i j) = F.Y i j) ∧
      ∃ x, algebraMap k C.L x = F.forward i j := by
  refine C.rigidity _ ?_
  filter_upwards [hs,F.smooth] with _ e h
  rw [e,show (1 : End k X) = LinearMap.id from rfl,mat_id,Matrix.one_mul] at h
  exact congrArg (· i j) h

/-- Coincides with specialized comparison matrix itself. -/
def Constant (e : D ≃ₗ[k] X) : Prop :=
  mat C.L F.c F.b e.toLinearMap = F.forward

variable {F}

theorem spec_constant : F.Constant (spec h t) := by
  ext i j
  obtain ⟨x,hx⟩ := (rigid F hs i j).2.2
  have l : algebraMap k R x = lift h i j := Subtype.ext hx
  change algebraMap k C.L (mat k F.c F.b (spec h t).toLinearMap i j) = _
  rw [mat_spec, Matrix.map_apply, ← l, AlgHom.commutes, Algebra.algebraMap_self_apply,hx]

omit hs in
theorem Constant.unique {e e' : D ≃ₗ[k] X}
    (he : F.Constant e) (he' : F.Constant e') : e = e' :=
  LinearEquiv.toLinearMap_injective (mat_injective (he.trans he'.symm))

theorem Constant.weil {e : D ≃ₗ[k] X} (he : F.Constant e) (w : W) (x : D) :
    e (D.r.ρ w x) = X.ρ (C.π w) (e x) := by
  suffices e.toLinearMap ∘ₗ D.r.ρ w = X.ρ (C.π w) ∘ₗ e.toLinearMap from
    LinearMap.congr_fun this x
  apply mat_injective (R := C.L) (b := F.c) (c := F.b)
  rw [mat_comp F.c, mat_comp F.b, he]
  have m := F.weil w
  rw [show F.Y.map (C.s w) = F.Y from Matrix.ext fun i j => (rigid F hs i j).2.1 w] at m
  simpa only [Matrix.map_mul,map_mat,forward] using congrArg (·.map C.eps) m.symm

variable (F)
include F in
theorem N_zero : D.N = 0 := by
  have m := F.mono
  rw [show F.Y.map C.d = 0 from Matrix.ext fun i j => (rigid F hs i j).1] at m
  have n : mat S F.c F.c D.N = 0 := F.inv.cancel_left (by rw [← m,Matrix.mul_zero])
  apply mat_injective (R := C.L) (b := F.c) (c := F.c)
  rw [← map_mat C.eps, ← map_mat C.eps (0 : End k D), map_zero, n]

end OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame
