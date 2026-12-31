module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Helpers for calculating with matrices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open Matrix Module

variable {R S : Type} [CommRing R] [CommRing S]
  {m n l : Type}

theorem map_one_mat [DecidableEq m] {F : Type} [FunLike F R S] [RingHomClass F R S]
    (f : F) : (1 : Matrix m m R).map f = 1 :=
  Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)

section Invertible

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Invertibility of a matrix (whose two index types may be different). -/
def MatInv (A : Matrix m n R) : Prop :=
  ∃ B : Matrix n m R, A * B = 1 ∧ B * A = 1

namespace MatInv

variable {A : Matrix m n R} (h : MatInv A)

def inv (h : MatInv A) : Matrix n m R := h.choose

theorem mul_inv : A * h.inv = 1 := h.choose_spec.1

theorem inv_mul : h.inv * A = 1 := h.choose_spec.2

theorem symm : MatInv h.inv := ⟨A, h.inv_mul, h.mul_inv⟩

include h

theorem cancel_left {B C : Matrix n l R} (he : A * B = A * C) : B = C := by
  simpa only [← Matrix.mul_assoc, h.inv_mul, Matrix.one_mul] using congrArg (h.inv * ·) he

theorem cancel_right {B C : Matrix l m R} (he : B * A = C * A) : B = C := by
  simpa only [Matrix.mul_assoc, h.mul_inv, Matrix.mul_one] using congrArg (· * h.inv) he

theorem mul [Fintype l] [DecidableEq l] {B : Matrix n l R} (h' : MatInv B) :
    MatInv (A * B) := by
  refine ⟨h'.inv * h.inv, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h'.mul_inv, Matrix.one_mul, h.mul_inv]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc h.inv, h.inv_mul, Matrix.one_mul, h'.inv_mul]

theorem map {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) : MatInv (A.map f) :=
  ⟨h.inv.map f, by rw [← Matrix.map_mul, h.mul_inv, map_one_mat],
    by rw [← Matrix.map_mul, h.inv_mul, map_one_mat]⟩

theorem transpose : MatInv Aᵀ :=
  ⟨h.invᵀ, by rw [← transpose_mul, h.inv_mul, transpose_one],
    by rw [← transpose_mul, h.mul_inv, transpose_one]⟩

variable [StrongRankCondition R]

theorem mul_rank [Fintype l] (B : Matrix n l R) : (A * B).rank = B.rank := by
  refine le_antisymm (rank_mul_le_right ..) ?_
  simpa only [← Matrix.mul_assoc, h.inv_mul, Matrix.one_mul] using
    rank_mul_le_right h.inv (A * B)

theorem rank_mul (B : Matrix l m R) : (B * A).rank = B.rank := by
  refine le_antisymm (rank_mul_le_left ..) ?_
  simpa only [Matrix.mul_assoc, h.mul_inv, Matrix.mul_one] using
    rank_mul_le_left (B * A) h.inv

theorem card_eq : Fintype.card m = Fintype.card n := by
  rw [← rank_one (R := R), ← rank_one (R := R), ← h.mul_inv, ← h.inv_mul, h.mul_rank,
    h.rank_mul]

end MatInv

end Invertible

variable {k : Type} [Field k] [Algebra k R]

theorem deriv_mul [Fintype n] (d : Derivation k R R) (A : Matrix m n R) (B : Matrix n l R) :
    (A * B).map d = A.map d * B + A * B.map d := by
  ext
  simp only [map_apply, Matrix.add_apply, mul_apply, _root_.map_sum, d.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [_root_.add_comm, _root_.mul_comm]

section Mat

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]
  [Fintype m] [DecidableEq m] [Fintype n] [Fintype l]
  (b : Basis m k U) (c : Basis n k V) (d : Basis l k W)

variable (R) in
/-- Matrix over an algebra. -/
def mat : (U →ₗ[k] V) →ₗ[k] Matrix n m R where
  toFun f := (LinearMap.toMatrix b c f).map (algebraMap k R)
  map_add' f g := by rw [_root_.map_add]; exact Matrix.map_add _ (_root_.map_add _) _ _
  map_smul' a f := by
    ext
    simp only [map_smul, map_apply, Matrix.smul_apply, RingHom.id_apply, Algebra.smul_def,
      Algebra.algebraMap_self_apply, _root_.map_mul]

theorem mat_id : mat R b b LinearMap.id = 1 := by
  change (LinearMap.toMatrix _ _ _).map _ = _
  rw [LinearMap.toMatrix_id, map_one_mat]

variable {b c d}

theorem mat_comp [DecidableEq n] (c : Basis n k V) (f : V →ₗ[k] W) (g : U →ₗ[k] V) :
    mat R b d (f ∘ₗ g) = mat R c d f * mat R b c g := by
  change (LinearMap.toMatrix _ _ _).map _ = _
  rw [LinearMap.toMatrix_comp _ c, Matrix.map_mul]
  rfl

theorem map_mat [Algebra k S] (φ : R →ₐ[k] S) (f : U →ₗ[k] V) :
    (mat R b c f).map φ = mat S b c f := by
  ext
  exact φ.commutes _

theorem deriv_mat (δ : Derivation k R R) (f : U →ₗ[k] V) :
    (mat R b c f).map δ = 0 := by
  ext
  exact δ.map_algebraMap _

theorem mat_injective [Nontrivial R] : Function.Injective (mat R b c) := by
  intro f g h
  exact (LinearMap.toMatrix b c).injective
    (Matrix.map_injective (algebraMap k R).injective h)

theorem exists_mat (A : Matrix n m R)
    (h : ∀ i j, ∃ x, (algebraMap k R) x = A i j) :
    ∃ f, mat R b c f = A := by
  choose a ha using h
  refine ⟨Matrix.toLin b c (Matrix.of a), ?_⟩
  change (LinearMap.toMatrix _ _ _).map _ = _
  rw [LinearMap.toMatrix_toLin]
  ext
  exact ha _ _

theorem mat_inv [DecidableEq n] (e : U ≃ₗ[k] V) : MatInv (mat R b c e.toLinearMap) :=
  ⟨mat R c b e.symm.toLinearMap,
    by rw [← mat_comp, LinearEquiv.comp_symm, mat_id],
    by rw [← mat_comp, LinearEquiv.symm_comp, mat_id]⟩

theorem mat_rank [StrongRankCondition R] [FiniteDimensional k V] (f : U →ₗ[k] V) :
    (mat R b c f).rank = finrank k (LinearMap.range f) := by
  classical
  let r := Module.finBasis k (LinearMap.range f)
  let i := (LinearMap.range f).subtype
  let p := f.rangeRestrict
  have hi : i ∘ₗ p = f := rfl
  apply le_antisymm
  · calc
      _ = (mat R r c i * mat R b r p).rank := by rw [← mat_comp, hi]
      _ ≤ _ := (rank_mul_le_right ..).trans (by simpa using (mat R b r p).rank_le_card_height)
  · obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    obtain ⟨j, hj⟩ := p.exists_rightInverse_of_surjective f.range_rangeRestrict
    have h : g ∘ₗ f ∘ₗ j = LinearMap.id := calc
      _ = (g ∘ₗ i) ∘ₗ (p ∘ₗ j) := rfl
      _ = _ := by rw [hg, hj]; rfl
    calc
      _ = (mat R c r g * (mat R b c f * mat R r b j)).rank := by
        rw [← mat_comp, ← mat_comp, h, mat_id, rank_one, Fintype.card_fin]
      _ ≤ _ := (rank_mul_le_right ..).trans (rank_mul_le_left ..)

end Mat

end OAI.NumberTheory.Langlands.LocalWD
