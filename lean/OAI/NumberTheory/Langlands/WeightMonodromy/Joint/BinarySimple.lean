module

public import OAI.NumberTheory.Langlands.FRep.Symmetric
public import OAI.NumberTheory.Langlands.FRep.Schur
public import OAI.NumberTheory.Langlands.FRep.Algebraic
import OAI.NumberTheory.Langlands.SU2SymmetricPowers

/-!
# Simplicity for binary symmetric powers

Diagonal torus plus a mixing element, following the SU2 argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LinearAlgebra.Langlands

open LAG Module _root_.SymmetricPower SymmetricPower
open scoped TensorProduct

variable {k : Type} [Field k] {G : Type*} [Group G]

lemma sym_subquotient (X : FRep k G) (n : ℕ) :
    (X.sym n).IsSubquotient (X.tensorPower n) := by
  let f : (X.tensorPower n).Hom (X.sym n) :=
    ⟨mk k (Fin n) X, fun g => by rw [FRep.ρ_sym, FRep.ρ_tensorPower, map_mk]⟩
  exact f.isSubquotient AddCon.mk'_surjective

lemma tensorPower_succ (X : FRep k G) (n : ℕ) :
    (X.tensorPower (n+1)).Iso ((X.tensorPower n).tensor X) :=
  (X.tensorPower_add n 1).trans ((FRep.Iso.refl _).tensor X.tensorPower_one)

lemma sym_algebraic [Coord k G] (X : FRep k G) (h : X.Algebraic) (n : ℕ) :
    (X.sym n).Algebraic := by
  suffices (X.tensorPower n).Algebraic from this.of_subquotient (sym_subquotient X n)
  induction n with
  | zero => exact X.tensorPower_zero.algebraic_iff.mpr FRep.algebraic_one
  | succ n ih => exact (tensorPower_succ X n).algebraic_iff.mpr (ih.tensor h)

lemma sym_one (X : FRep k G) : (X.sym 1).Iso X := by
  have he : (X.sym 1).dim = X.dim := by simp
  have h : (X.sym 1).IsSubquotient X := by
    exact (sym_subquotient X 1).trans X.tensorPower_one.isSubquotient
  exact h.iso_of_dim he

variable [CharZero k]

lemma simple_sym_taut {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (b : Basis (Fin 2) k V) (n : ℕ) :
    ((FRep.taut k V).sym n).Simple := by
  classical
  -- A mixer
  let M : Matrix (Fin 2) (Fin 2) k := !![1,1;1,2]
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [M]
  obtain ⟨u, hu⟩ := hM.map (LinearMap.toMatrixAlgEquiv b).symm
  have he i j : b.repr (u.val (b i)) j ≠ 0 := by
    have hm : LinearMap.toMatrix b b u.val = M := by
      rw [hu]
      exact (LinearMap.toMatrixAlgEquiv b).apply_symm_apply _
    rw [← LinearMap.toMatrix_apply, hm]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hm (s : Sym (Fin 2) n) :=
    mixer b u.val 0 (fun i => he i 0) (he 0) s
  refine FRep.simple_of_mixer _ (basis b n) ?_ (Sym.ofTuple (fun _ => 0)) u
    (fun s => (hm s).1) (fun s => (hm s).2)
  intro i j h
  -- Separated weights
  let e := Equiv.ofBijective _ (binaryIndex_bijective n)
  let r : Fin 2 → kˣ := ![1, Units.mk0 2 (by norm_num)]
  refine ⟨diagonal b r, fun s => 2 ^ (e.symm s).val, fun s => ?_, ?_⟩
  · have hs := map_binaryBasis_of_diagonal b b _ (fun t => (r t).val)
      (diagonal_apply b r) (e.symm s)
    rw [binaryBasis_apply, show binaryIndex (e.symm s) = s from e.apply_symm_apply _] at hs
    change _ = ((1 : k)^_ * 2^_) • _ at hs
    rw [one_pow, one_mul] at hs
    exact hs
  · have : 2 ^ (e.symm i).val ≠ (2 : ℕ) ^ (e.symm j).val :=
      (pow_right_strictMono₀ (by decide)).injective.ne
        (Fin.val_injective.ne (e.symm.injective.ne h))
    dsimp only
    exact_mod_cast this

lemma simple_sym_dense (X : FRep k G) (hd : X.dim = 2)
    (h : ZDense k (Set.range X.ρ.asGroupHom)) (n : ℕ) : (X.sym n).Simple :=
  ((sym_algebraic _ (FRep.algebraic_taut X) n).simple_comp_iff h).mpr
    (simple_sym_taut (finBasisOfFinrankEq _ _ hd) n)

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
