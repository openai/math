/-
Contains adapted expUnitary_argSelfAdjoint from
Mathlib.Analysis.CStarAlgebra.Unitary.Connected, changed to
finite spectrum. Original notice:

Copyright (c) 2025 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux

Also uses private phase_exp_H from OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Completion.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.UnitaryControls
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import all OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Unitary
import Mathlib.Tactic.Group

-- To reuse phase_exp_H (spectral decomposition here).

/-! # Perfectness -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ComplexGL

variable {Q : Type} [Fintype Q] [DecidableEq Q]
local notation "Acl" => Matrix Q Q ℂ

section
open Complex Unitary selfAdjoint
open scoped Matrix.Norms.L2Operator

-- Adapted as described above.
private lemma roundTrip {A : Type} [CStarAlgebra A]
    (u : unitary A) (h : (spectrum ℂ (u : A)).Finite) : ∃ H : selfAdjoint A,
      u.val = NormedSpace.exp (I • H.val) := by
  suffices expUnitary (argSelfAdjoint u) = u from
    ⟨_, (congrArg Subtype.val this.symm).trans (expUnitary_coe _)⟩
  apply Subtype.ext
  have : ContinuousOn arg (spectrum ℂ (u : A)) := h.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : A)]
  refine cfc_congr fun y hy => ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have e : I * y.arg = log y :=
    Complex.ext (by simp [log_re,hy₁]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ,e] using exp_log (show y ≠ 0 by intro h; simp [h] at hy₁)

private lemma asExp {g : ComplexGL Q} (h : Uni g) :
    ∃ H : selfAdjoint Acl, g.val = NormedSpace.exp (I • H.val) :=
  @roundTrip Acl {} ⟨_,h⟩ (Matrix.finite_spectrum _)

end

section
open Complex
open scoped Matrix.Norms.Frobenius

-- As in Interpolation private phase_exp_H (formulated here for gates).
open Matrix hiding diag in
private lemma resolve {g : ComplexGL Q} (h : Uni g) :
    ∃ p : ComplexGL Q, ∃ d : Q → Circle, Uni p ∧
      g = p * diag (Circle.toUnits ∘ d) * p⁻¹ := by
  obtain ⟨H,t⟩ := asExp h
  have hh : H.val.IsHermitian := H.property
  obtain ⟨p,d,e⟩ := Interpolation.phase_exp_H hh
  exact ⟨Unitary.toUnits p,d,p.prop, Units.ext (t.trans e)⟩

end

lemma IsSpecialUnitary.one : IsSpecialUnitary (1 : ComplexGL Q) :=
  ⟨.one,Matrix.det_one⟩

lemma twisted [Nonempty Q] {g : ComplexGL Q} (h : Uni g) :
    ∃ v : ComplexGL Q, IsSpecialUnitary v ∧ ∀ a, v*a*v⁻¹ = g*a*g⁻¹ := by
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq g.val.det⁻¹ (Fintype.card_pos (α := Q))
  have n : ‖z‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_pos (α := Q)).ne' |>.mp
    rw [← norm_pow,e,norm_inv,CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary h),
      inv_one, one_pow]
  let d : ComplexGL Q := diag fun _ => Units.mk0 z (norm_ne_zero_iff.mp (by rw [n]; simp))
  refine ⟨g*d,⟨h.mul (Uni.diag (fun _ => n)),?_⟩,fun a => ?_⟩
  · simp [d,e,mul_inv_cancel₀ (det_ne g)]
  · have c : d*a=a*d := by
      ext
      simp [d,mul_comm]
    rw [mul_inv_rev,mul_assoc g d a,c]
    group

private lemma unwind_fin {n : ℕ} (d : Fin n → Circle) (h : ∏ i, d i = 1) :
    ∃ a : Fin n → Circle, ∀ i, d i = a (finRotate n i) * (a i)⁻¹ := by
  cases n with
  | zero => exact ⟨d,fun i => i.elim0⟩
  | succ n =>
    let f (j : ℕ) := if hj : j < n+1 then d ⟨j,hj⟩ else 1
    have hf (i : Fin (n+1)) : f i = d i := dite_eq_left i.isLt
    let p k := ∏ j ∈ Finset.range k, f j
    have q : p (n+1) = 1 := by
      rw [show p _ = _ from (Fin.prod_univ_eq_prod_range f (n+1)).symm]
      simp_rw [hf,h]
    refine ⟨fun i => p i,fun i => ?_⟩
    have e : p (finRotate _ i) = p (i.val+1) := by
      rw [finRotate_apply,Fin.val_add_one]
      split
      · subst i
        rw [Fin.val_last,q]; simp [p]
      · rfl
    beta_reduce
    rw [e]
    unfold p
    rw [Finset.prod_range_succ,hf,mul_comm _ (d i),mul_inv_cancel_right]

omit [DecidableEq Q] in
private lemma unwind (d : Q → Circle) (h : ∏ i, d i = 1) :
    ∃ (a : Q → Circle) (σ : Equiv.Perm Q), ∀ i, d i = a (σ i) * (a i)⁻¹ := by
  let e := Fintype.equivFin Q
  obtain ⟨a,k⟩ := unwind_fin (d ∘ e.symm) ((e.symm.prod_comp d).trans h)
  exact ⟨a ∘ e,e.trans ((finRotate _).trans e.symm),fun i => by simpa using k (e i)⟩

private lemma specialUnitaryCommutator {g : ComplexGL Q} (h : IsSpecialUnitary g) :
    ∃ a b : ComplexGL Q, Uni a ∧ Uni b ∧ groupCommutator a b = g := by
  obtain ⟨p,d,hp,rfl⟩ := resolve h.1
  have hd : ∏ i, d i = 1 := by
    have z := h.2
    rw [Units.val_mul, Matrix.det_mul_comm,
      ← Units.val_mul, inv_mul_cancel_left,diag_val,Matrix.det_diagonal] at z
    apply Subtype.ext
    exact (map_prod Circle.coeHom _ _).trans z
  obtain ⟨a,σ,t⟩ := unwind d hd
  let b := diag (Circle.toUnits ∘ a)
  let c := perm σ.symm
  have hb : Uni b := .diag (fun _ => Circle.norm_coe _)
  have w : diag (Circle.toUnits ∘ d) = groupCommutator c b := by
    unfold groupCommutator c b
    rw [perm_conj,wire_diag,←map_inv,←map_mul]
    apply congrArg
    funext i
    simp only [Function.comp_apply,t,map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,
      Equiv.symm_symm]
  rw [w]
  refine ⟨p*c*p⁻¹,p*b*p⁻¹,(hp.mul (.perm _)).mul hp.inv,(hp.mul hb).mul hp.inv,?_⟩
  unfold groupCommutator
  group

lemma perfect [Nonempty Q] (g : ComplexGL Q) (h : IsSpecialUnitary g) :
    ∃ a b : ComplexGL Q, IsSpecialUnitary a ∧ IsSpecialUnitary b ∧ groupCommutator a b = g := by
  obtain ⟨u,v,hu,hv,rfl⟩ := specialUnitaryCommutator h
  obtain ⟨a,ha,e⟩ := twisted hu
  obtain ⟨b,hb,f⟩ := twisted hv
  refine ⟨a,b,ha,hb,?_⟩
  rw [groupCommutator,e]
  simp only [groupCommutator,mul_assoc] at *
  rw [f]

lemma pinpoint : Pinpoint := by
  classical
  intro X Y G _ _ _ _ f x y g hg
  obtain ⟨a,b,ha,hb,t⟩ := perfect g hg
  refine ⟨(fun y' => if y'=y then a else 1), (fun z => if z=y+f x then b else 1),
    fun y' => ⟨by beta_reduce; split; exact ha; exact .one,
      by beta_reduce; split; exact hb; exact .one⟩,
    fun _ h => ite_eq_right h,fun _ h => ite_eq_right h, by simp [t], ?_⟩
  intro x' y' ne
  by_cases h : y'=y
  · subst y'
    have : x' ≠ x := fun e => ne (by rw [e])
    simp [groupCommutator,this]
  · simp [groupCommutator,h]

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
