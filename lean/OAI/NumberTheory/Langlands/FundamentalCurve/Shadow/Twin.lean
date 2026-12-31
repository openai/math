module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Twin projectors

Elementary Galois algebra calculation for integral scalar algebraic
closure (Lemma fc:stack:field). Given commuting left and
right actions of a finite Galois extension, color the pair by its
relative position (an element of the Galois group) with orthogonal
projectors. For three commuting actions colors multiply.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin

open scoped TensorProduct
open Module

section
variable (k F : Type*) [Field k] [Field F] [Algebra k F]

def evaluate : F ⊗[k] F →ₐ[k] (Gal(F/k) → F) :=
  AlgHom.pi fun σ => Algebra.TensorProduct.lift (AlgHom.id k F) σ.toAlgHom
    fun _ _ => Commute.all ..

variable {k F}

theorem evaluate_tmul (a b : F) (σ : Gal(F/k)) :
    evaluate k F (a ⊗ₜ[k] b) σ = a * σ b := by simp [evaluate]

private theorem distinguish {σ τ : Gal(F/k)} (h : σ ≠ τ) :
    ∃ x, evaluate k F x σ = 1 ∧ evaluate k F x τ = 0 := by
  obtain ⟨y,d⟩ : ∃ y, σ y ≠ τ y := by
    by_contra! hh
    exact h (DFunLike.ext _ _ hh)
  refine ⟨((σ y - τ y)⁻¹ ⊗ₜ[k] 1) * ((1 ⊗ₜ[k] y) - (τ y ⊗ₜ[k] 1)), ?_, ?_⟩
    <;> simp [evaluate_tmul,sub_ne_zero.mpr d]

private theorem interpolate (σ : Gal(F/k)) (S : Finset Gal(F/k)) (h : σ ∉ S) (a : F) :
    ∃ x, evaluate k F x σ = a ∧ ∀ τ ∈ S, evaluate k F x τ = 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨a ⊗ₜ[k] 1, by simp [evaluate_tmul], by simp⟩
  | @insert υ S _ ih =>
    obtain ⟨x,xσ,xS⟩ := ih fun m => h (Finset.mem_insert_of_mem m)
    obtain ⟨y,yσ,yυ⟩ := distinguish (σ := σ) (τ := υ) (by rintro rfl; exact h (by simp))
    refine ⟨x*y, by simp [xσ,yσ], ?_⟩
    simp +contextual [yυ,xS]

variable [FiniteDimensional k F]

theorem evaluate_surjective : Function.Surjective (evaluate k F) := by
  classical
  intro a
  choose x diag off using (fun σ =>
    interpolate σ (Finset.univ.erase σ) (Finset.notMem_erase _ _) (a σ))
  refine ⟨∑ σ, x σ, ?_⟩
  rw [map_sum]
  funext σ
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _), diag]
  exact fun τ _ ne => off τ σ (by simp [ne.symm])

variable [IsGalois k F]

theorem evaluate_injective : Function.Injective (evaluate k F) := by
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evaluate k F).toLinearMap) (by
      rw [finrank_tensorProduct, finrank_pi_fintype, Finset.sum_const,
          Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      rfl)).mpr evaluate_surjective

open scoped Classical in
def delta (σ τ : Gal(F/k)) : F := if σ = τ then 1 else 0

def cell (σ : Gal(F/k)) : F ⊗[k] F :=
  (evaluate_surjective (delta σ)).choose

omit [IsGalois k F] in

theorem evaluate_cell [DecidableEq Gal(F/k)] (σ τ : Gal(F/k)) :
    evaluate k F (cell σ) τ = if σ = τ then 1 else 0 := by
  rw [cell,(evaluate_surjective (delta σ)).choose_spec]
  by_cases h : σ = τ <;> simp [delta,h]

end

variable (k F A : Type*) [Field k] [Field F] [Algebra k F] [Ring A] [Algebra k A]

structure Pair where
  L : F →ₐ[k] A
  R : F →ₐ[k] A
  cross (a b) : Commute (L a) (R b)

variable {k F A}

namespace Pair

variable (p : Pair k F A)

def act : F ⊗[k] F →ₐ[k] A := Algebra.TensorProduct.lift p.L p.R p.cross

theorem act_tmul (a b : F) : p.act (a ⊗ₜ[k] b) = p.L a * p.R b :=
  Algebra.TensorProduct.lift_tmul ..

variable [FiniteDimensional k F]

def lamp (σ : Gal(F/k)) : A := p.act (cell σ)

variable {B : Type*} [Ring B] [Algebra k B]

theorem commute (x : A) (l : ∀ a, Commute (p.L a) x) (r : ∀ a, Commute (p.R a) x)
    (σ : Gal(F/k)) : Commute (p.lamp σ) x := by
  unfold lamp
  induction cell σ with
  | tmul a b =>
    rw [act_tmul]
    exact (l a).mul_left (r b)
  | add a b h i =>
    rw [map_add]
    exact h.add_left i

theorem commute_L (σ : Gal(F/k)) (a : F) : Commute (p.lamp σ) (p.L a) :=
  p.commute _ (fun _ => (Commute.all ..).map p.L) (fun _ => (p.cross ..).symm) _

theorem commute_R (σ : Gal(F/k)) (a : F) : Commute (p.lamp σ) (p.R a) :=
  p.commute _ (fun _ => p.cross ..) (fun _ => (Commute.all ..).map p.R) _

theorem map_lamp (q : Pair k F B) (h : A →+* B)
    (l : ∀ a, h (p.L a) = q.L a) (r : ∀ a, h (p.R a) = q.R a)
    (σ : Gal(F/k)) : h (p.lamp σ) = q.lamp σ := by
  unfold lamp
  induction cell σ with
  | tmul => simp [act_tmul,l,r]
  | add _ _ hi hj => simp only [map_add,hi,hj]

variable [IsGalois k F]

theorem lamp_sum : ∑ σ, p.lamp σ = 1 := by
  classical
  unfold lamp
  rw [← map_sum, ← map_one p.act]
  apply congrArg p.act
  apply evaluate_injective
  rw [map_sum,map_one]
  funext τ
  simp [Finset.sum_apply,evaluate_cell]

theorem lamp_mul [DecidableEq Gal(F/k)] (σ τ : Gal(F/k)) :
    p.lamp σ * p.lamp τ = if σ = τ then p.lamp σ else 0 := by
  have h : cell σ * cell τ = if σ = τ then cell σ else 0 := by
    apply evaluate_injective
    rw [map_mul]
    funext υ
    by_cases e : σ = υ <;> by_cases d : σ = τ <;>
      subst_vars <;> simp_all [evaluate_cell,Ne.symm]
  rw [lamp,lamp,← map_mul,h]
  split <;> simp

theorem tilt (σ : Gal(F/k)) (a : F) :
    p.R a * p.lamp σ = p.L (σ a) * p.lamp σ := by
  classical
  have h : (1 ⊗ₜ[k] a) * cell σ = (σ a ⊗ₜ[k] 1) * cell σ := by
    apply evaluate_injective
    rw [map_mul,map_mul]
    funext τ
    by_cases e : σ = τ <;> simp [evaluate_tmul,evaluate_cell,e]
  simpa [act_tmul,lamp] using congrArg p.act h

theorem detect (σ : Gal(F/k)) (x : A) (h : ∀ a, p.R a * x = p.L (σ a) * x) :
    p.lamp σ * x = x := by
  conv_rhs => rw [← one_mul x, ← p.lamp_sum, Finset.sum_mul]
  symm; refine Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) ?_
  intro τ _ ne
  obtain ⟨a,d⟩ : ∃ a, τ a ≠ σ a := by
    by_contra! hh
    exact ne (DFunLike.ext _ _ hh)
  apply (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr d)).map p.L).mul_right_eq_zero).mp
  rw [map_sub,sub_mul,← mul_assoc (p.L (τ a)),← p.tilt,mul_assoc,
      ← (p.commute_R τ a).left_comm, h, (p.commute_L ..).left_comm,sub_self]

end Pair

variable (k F A)

structure Trip where
  L : F →ₐ[k] A
  M : F →ₐ[k] A
  R : F →ₐ[k] A
  lm (a b) : Commute (L a) (M b)
  lr (a b) : Commute (L a) (R b)
  mr (a b) : Commute (M a) (R b)

variable {k F A} [FiniteDimensional k F]

namespace Trip

variable (p : Trip k F A)
def LM : Pair k F A := ⟨p.L,p.M,p.lm⟩
def LR : Pair k F A := ⟨p.L,p.R,p.lr⟩
def MR : Pair k F A := ⟨p.M,p.R,p.mr⟩

theorem commute_R (σ : Gal(F/k)) (a) : Commute (p.LM.lamp σ) (p.R a) :=
  p.LM.commute _ (fun _ => p.lr ..) (fun _ => p.mr ..) _

theorem commute (σ τ : Gal(F/k)) : Commute (p.MR.lamp τ) (p.LM.lamp σ) :=
  p.MR.commute _ (fun _ => (p.LM.commute_R ..).symm) (fun _ => (p.commute_R ..).symm) _

def joint (i : Gal(F/k) × Gal(F/k)) := p.LM.lamp i.1 * p.MR.lamp i.2

variable [IsGalois k F]

theorem joint_sum : ∑ i, p.joint i = 1 := by
  simp [Fintype.sum_prod_type,joint,← Finset.mul_sum,Pair.lamp_sum]

theorem joint_mul [DecidableEq Gal(F/k)] (i j) :
    p.joint i * p.joint j = if i = j then p.joint i else 0 := by
  rw [joint,joint,(commute ..).mul_mul_mul_comm,Pair.lamp_mul,Pair.lamp_mul]
  by_cases h : i.2 = j.2 <;> simp [Prod.ext_iff,h]

theorem lm_joint (i : Gal(F/k) × Gal(F/k)) :
    p.LM.lamp i.1 * p.joint i = p.joint i := by
  classical
  rw [joint,← mul_assoc,Pair.lamp_mul,ite_eq_left rfl]

theorem mr_joint (i : Gal(F/k) × Gal(F/k)) :
    p.MR.lamp i.2 * p.joint i = p.joint i := by
  classical
  rw [joint,(p.commute ..).left_comm,Pair.lamp_mul,ite_eq_left rfl]

theorem lr_joint (i : Gal(F/k) × Gal(F/k)) :
    p.LR.lamp (i.1 * i.2) * p.joint i = p.joint i := by
  apply Pair.detect
  intro a
  calc
    _ = p.M (i.2 a) * p.joint i := by
      change p.MR.R a * p.joint i = p.MR.L (i.2 a) * p.joint i
      rw [← p.mr_joint i,← mul_assoc,p.MR.tilt,mul_assoc]
    _ = p.L (i.1 (i.2 a)) * p.joint i := by
      change p.LM.R (i.2 a) * _ = p.LM.L (i.1 (i.2 a)) * _
      rw [← p.lm_joint i,← mul_assoc,p.LM.tilt,mul_assoc]

end Trip
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
