module

public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Pi

/-!
# Matrix tools for palettes

Square matrices acting on rows of vectors. And extending a matrix along
an embedding of index sets, by identity outside; e.g., a circuit on a
part of an array.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {ι κ : Type*}

section
open scoped Matrix.Module

variable (S : Type*) [Semiring S] {R : Type*} [CommRing R]
    [Fintype ι] {V : Type*} [AddCommGroup V]
    [Module R V] [Module S V] [SMulCommClass R S V]

/-- Matrix acting on the rows. -/
def rows (P : Matrix ι ι R) : (ι → V) →ₗ[S] (ι → V) where
  toFun x := fun i ↦ ∑ j, P i j • x j
  map_add' x y := by ext; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

theorem rows_apply (P : Matrix ι ι R) (x : ι → V) (i : ι) :
    rows S P x i = ∑ j, P i j • x j := rfl

variable [DecidableEq ι]

@[simp]
theorem rows_one :
    rows S (V := V) (1 : Matrix ι ι R) = .id :=
  LinearMap.ext fun x ↦ one_smul (Matrix ι ι R) x

theorem rows_mul (P Q : Matrix ι ι R) :
    rows S (V := V) (P * Q) = rows S P ∘ₗ rows S Q :=
  LinearMap.ext fun x ↦ mul_smul P Q x

theorem rows_transvection (i j : ι) (a : R) (x : ι → V) :
    rows S (Matrix.transvection i j a) x = x + Pi.single i (a • x j) := by
  change Matrix.transvection i j a • x = _
  rw [Matrix.transvection, add_smul, one_smul, Matrix.Module.single_smul]

end

section
variable {R : Type*} [CommRing R] [DecidableEq κ] (e : ι ↪ κ)

/-- Extend a matrix by identity. -/
def extendRows (P : Matrix ι ι R) : Matrix κ κ R :=
  Matrix.of <| Function.extend e (fun i ↦ Function.extend e (P i) (fun _ ↦ 0))
    (1 : Matrix κ κ R)

@[simp]
theorem extendRows_apply (P : Matrix ι ι R) (i j : ι) :
    extendRows e P (e i) (e j) = P i j := by
  erw [extendRows, Matrix.of_apply, e.injective.extend_apply, e.injective.extend_apply]

theorem extendRows_out (P : Matrix ι ι R) {k : κ} (hk : k ∉ Set.range e) (l : κ) :
    extendRows e P k l = if k = l then 1 else 0 := by
  erw [extendRows, Matrix.of_apply, Function.extend_apply' _ _ _ hk, Matrix.one_apply]

theorem extendRows_zero (P : Matrix ι ι R) (i : ι) {k : κ} (hk : k ∉ Set.range e) :
    extendRows e P (e i) k = 0 := by
  erw [extendRows, Matrix.of_apply, e.injective.extend_apply, Function.extend_apply' _ _ _ hk]

@[simp]
theorem extendRows_one [DecidableEq ι] :
    extendRows e (1 : Matrix ι ι R) = 1 := by
  ext k l
  rw [Matrix.one_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hl
      simp only [extendRows_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    rw [extendRows_zero e _ i hl, ite_eq_right (fun h ↦ hl ⟨i,h⟩)]
  exact extendRows_out e _ hk _

@[simp]
theorem extendRows_transvection [DecidableEq ι] (i j : ι) (a : R) :
    extendRows e (Matrix.transvection i j a) = Matrix.transvection (e i) (e j) a := by
  ext k l
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨m,rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨n,rfl⟩ := hl
      simp only [extendRows_apply, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
    rw [extendRows_zero e _ m hl, ite_eq_right (fun h ↦ hl ⟨m,h⟩), ite_eq_right (fun h ↦ hl ⟨j,h.2⟩), add_zero]
  rw [extendRows_out e _ hk, ite_eq_right (fun h : e i = k ∧ _ ↦ hk ⟨i,h.1⟩), add_zero]

theorem extendRows_mul [Fintype ι] [Fintype κ] (P Q : Matrix ι ι R) :
    extendRows e (P * Q) = extendRows e P * extendRows e Q := by
  ext k l
  rw [Matrix.mul_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    have h : _ = ∑ j, extendRows e P (e i) (e j) * extendRows e Q (e j) l :=
      (Fintype.sum_of_injective e e.injective
        (fun j ↦ extendRows e P (e i) (e j) * extendRows e Q (e j) l)
        (fun j ↦ extendRows e P (e i) j * extendRows e Q j l)
        (fun j hj ↦ by rw [extendRows_zero e _ i hj, zero_mul]) (fun _ ↦ rfl)).symm
    rw [h]
    by_cases hl : l ∈ Set.range e
    · obtain ⟨m,rfl⟩ := hl
      simp only [extendRows_apply, Matrix.mul_apply]
    simp only [extendRows_zero e _ _ hl, mul_zero, Finset.sum_const_zero]
  simp [extendRows_out e _ hk]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
