module

public import OAI.Probability.Langlands.Cov.Ray
public import OAI.Probability.Langlands.CovarianceLogVolume
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Row space orthogonal projections
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable {A : Matrix κ ι ℂ} {B : Matrix ν ι ℂ} {P Q : Herm ι}

namespace RowProj

theorem idempotent (h : RowProj A P) : P.val * P.val = P.val := by
  obtain ⟨L, hL⟩ := h.2
  calc
    _ = (L * A) * P.val := congrArg (· * P.val) hL
    _ = _ := by rw [Matrix.mul_assoc, h.1, hL]

theorem unique (h : RowProj A P) (h' : RowProj A Q) : P = Q := by
  have aux {P Q : Herm ι} (h : RowProj A P) (h' : RowProj A Q) :
      P.val * Q.val = P.val := by
    obtain ⟨L,hL⟩ := h.2
    rw [hL, Matrix.mul_assoc, h'.1]
  apply Herm.ext
  have e := congrArg Matrix.conjTranspose (aux h' h)
  simpa [aux h h'] using e

end RowProj

theorem rank_iff_vecMul_injective :
    A.rank = Fintype.card κ ↔ Function.Injective fun v ↦ v ᵥ* A := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.vecMul_injective_iff,
    linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

omit [Fintype κ] in
theorem rank_mul_frame [DecidableEq ι] (A : Matrix κ ι ℂ) (F : Frame ι) :
    (A * (F : Matrix ι ι ℂ)).rank = A.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit)

omit [Fintype ι] [Fintype κ] in
theorem rows_le_iff :
    Submodule.span ℂ (Set.range A.row) ≤ Submodule.span ℂ (Set.range B.row) ↔
    ∃ C : Matrix κ ν ℂ, A = C * B := by
  rw [Submodule.span_le, Set.range_subset_iff, ← range_vecMulLinear]
  constructor
  · intro h
    choose c hc using h
    exact ⟨Matrix.of c, Matrix.ext fun i j ↦ congrFun (hc i).symm j⟩
  · rintro ⟨C,rfl⟩ i
    exact ⟨C i, rfl⟩

omit [Fintype ι] [Fintype κ] [Fintype ν] in
/-- Same row space. -/
def SameRows (A : Matrix κ ι ℂ) (B : Matrix ν ι ℂ) : Prop :=
  Submodule.span ℂ (Set.range A.row) = Submodule.span ℂ (Set.range B.row)

omit [Fintype ι] in
theorem sameRows_iff :
    SameRows A B ↔
    (∃ C : Matrix κ ν ℂ, A = C * B) ∧ (∃ D : Matrix ν κ ℂ, B = D * A) := by
  rw [SameRows, le_antisymm_iff, rows_le_iff, rows_le_iff]

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem SameRows.symm (h : SameRows A B) : SameRows B A := Eq.symm h

theorem SameRows.rank_eq (h : SameRows A B) : A.rank = B.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    show Submodule.span _ _ = _ from h]

theorem SameRows.mul_right (h : SameRows A B) {σ : Type*} (M : Matrix ι σ ℂ) :
    SameRows (A * M) (B * M) := by
  rw [sameRows_iff] at h ⊢
  obtain ⟨⟨C,hC⟩,⟨D,hD⟩⟩ := h
  exact ⟨⟨C, by rw [hC, Matrix.mul_assoc]⟩, ⟨D, by rw [hD, Matrix.mul_assoc]⟩⟩

theorem exists_sameRows (A : Matrix κ ι ℂ) :
    ∃ B : Matrix (Fin A.rank) ι ℂ, SameRows A B := by
  let S := Submodule.span ℂ (Set.range A.row)
  let b := Module.finBasisOfFinrankEq ℂ S A.rank_eq_finrank_span_row.symm
  refine ⟨Matrix.of fun i ↦ (b i).val, ?_⟩
  change S = Submodule.span ℂ (Set.range (S.subtype ∘ b))
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq]
  simp

theorem RowProj.transfer (hp : RowProj A P) (h : SameRows A B) : RowProj B P := by
  obtain ⟨⟨C,hC⟩,⟨D,hD⟩⟩ := sameRows_iff.mp h
  obtain ⟨hm, L,hL⟩ := hp
  exact ⟨by rw [hD, Matrix.mul_assoc, hm],
    L * C, by rw [hL, hC, Matrix.mul_assoc]⟩

section

variable [DecidableEq κ]

omit [DecidableEq κ] in
theorem gram_posDef (ha : A.rank = Fintype.card κ) : (A * Aᴴ).PosDef := by
  classical
  simpa only [Matrix.mul_one] using (Matrix.PosDef.one (n := ι)).mul_mul_conjTranspose_same
    (rank_iff_vecMul_injective.mp ha)

private theorem proj_formula_aux (ha : A.rank = Fintype.card κ) :
    ∃ P, RowProj A P ∧ P.val = Aᴴ * (A * Aᴴ)⁻¹ * A ∧ P.tr = Fintype.card κ := by
  have h : A * (Aᴴ * (A * Aᴴ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef ha).isUnit
  refine ⟨.mk _ ?_, ⟨?_, _, rfl⟩, rfl, ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]
  · erw [Herm.val_mk, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · erw [Herm.tr, Herm.val_mk, Matrix.trace_mul_comm, h]
    simp

end

theorem exists_rowProj (A : Matrix κ ι ℂ) :
    ∃ P, RowProj A P ∧ P.tr = A.rank := by
  obtain ⟨B,h⟩ := exists_sameRows A
  obtain ⟨P,hp,_,ht⟩ := proj_formula_aux (A := B) (by rw [Fintype.card_fin, ← h.rank_eq])
  exact ⟨P, hp.transfer h.symm, by rwa [Fintype.card_fin] at ht⟩

/-- Orthogonal projection onto the row space. -/
def proj (A : Matrix κ ι ℂ) : Herm ι := (exists_rowProj A).choose

theorem rowProj_proj (A : Matrix κ ι ℂ) : RowProj A (proj A) :=
  (exists_rowProj A).choose_spec.1

@[simp] theorem tr_proj (A : Matrix κ ι ℂ) : (proj A).tr = A.rank :=
  (exists_rowProj A).choose_spec.2

theorem RowProj.eq_proj (h : RowProj A P) : P = proj A :=
  h.unique (rowProj_proj A)

@[simp]
theorem norm_proj_sq (A : Matrix κ ι ℂ) : ‖proj A‖ ^ 2 = A.rank := by
  rw [← real_inner_self_eq_norm_sq, Herm.inner_eq_trace, (rowProj_proj A).idempotent]
  exact tr_proj A

theorem proj_formula [DecidableEq κ] (ha : A.rank = Fintype.card κ) :
    (proj A).val = Aᴴ * (A * Aᴴ)⁻¹ * A := by
  obtain ⟨P,h,e,_⟩ := proj_formula_aux ha
  rwa [← h.eq_proj]

theorem SameRows.proj_eq (h : SameRows A B) : proj A = proj B :=
  ((rowProj_proj A).transfer h).eq_proj

end OAI.Probability.Langlands.Cov
