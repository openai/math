module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Analyticity of matrix operations and positivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixAnalytic

open OAI.NumberTheory.Transcendence.MatrixAnalytic

open Matrix
open scoped Matrix.Norms.Elementwise

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable {K : Type*} [NontriviallyNormedField K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] {x : E}

section Module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]

lemma analyticAt_matrix_iff {A : E → Matrix m n F} :
    AnalyticAt K A x ↔ ∀ i j, AnalyticAt K (fun y => A y i j) x :=
  (analyticAt_pi_iff (f := fun i y j => A y i j)).trans <|
    forall_congr' fun i => analyticAt_pi_iff (f := fun j y => A y i j)

lemma AnalyticAt.matrix_apply {A : E → Matrix m n F} (h : AnalyticAt K A x) (i j) :
    AnalyticAt K (fun y => A y i j) x :=
  analyticAt_matrix_iff.mp h i j

lemma AnalyticAt.pi_apply {v : E → m → F} (h : AnalyticAt K v x) (i) :
    AnalyticAt K (fun y => v y i) x :=
  (analyticAt_pi_iff (f := fun i y => v y i)).mp h i

lemma AnalyticAt.matrix_transpose {A : E → Matrix m n F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y)ᵀ) x :=
  analyticAt_matrix_iff.mpr fun i j => h.matrix_apply j i

lemma AnalyticAt.matrix_submatrix {A : E → Matrix m n F} (h : AnalyticAt K A x)
    (r : p → m) (c : q → n) :
    AnalyticAt K (fun y => (A y).submatrix r c) x :=
  analyticAt_matrix_iff.mpr fun i j => h.matrix_apply (r i) (c j)

lemma AnalyticAt.fromCols {A : E → Matrix m n F} {B : E → Matrix m p F}
    (ha : AnalyticAt K A x) (hb : AnalyticAt K B x) :
    AnalyticAt K (fun y => Matrix.fromCols (A y) (B y)) x := by
  rw [analyticAt_matrix_iff]
  rintro i (j | j)
  · exact ha.matrix_apply i j
  · exact hb.matrix_apply i j

lemma AnalyticAt.fromRows {A : E → Matrix m n F} {B : E → Matrix p n F}
    (ha : AnalyticAt K A x) (hb : AnalyticAt K B x) :
    AnalyticAt K (fun y => Matrix.fromRows (A y) (B y)) x := by
  rw [analyticAt_matrix_iff]
  rintro (i | i) j
  · exact ha.matrix_apply i j
  · exact hb.matrix_apply i j

lemma AnalyticAt.fromBlocks {A : E → Matrix m n F} {B : E → Matrix m p F}
    {C : E → Matrix q n F} {D : E → Matrix q p F}
    (ha : AnalyticAt K A x) (hb : AnalyticAt K B x)
    (hc : AnalyticAt K C x) (hd : AnalyticAt K D x) :
    AnalyticAt K (fun y => Matrix.fromBlocks (A y) (B y) (C y) (D y)) x := by
  simp_rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)

lemma AnalyticAt.toCols₁ {A : E → Matrix m (n ⊕ p) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toCols₁) x :=
  h.matrix_submatrix id Sum.inl

lemma AnalyticAt.toCols₂ {A : E → Matrix m (n ⊕ p) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toCols₂) x :=
  h.matrix_submatrix id Sum.inr

lemma AnalyticAt.toRows₁ {A : E → Matrix (m ⊕ p) n F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toRows₁) x :=
  h.matrix_submatrix Sum.inl id

lemma AnalyticAt.toRows₂ {A : E → Matrix (m ⊕ p) n F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toRows₂) x :=
  h.matrix_submatrix Sum.inr id

lemma AnalyticAt.toBlocks₁₁ {A : E → Matrix (m ⊕ p) (n ⊕ q) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toBlocks₁₁) x :=
  h.matrix_submatrix Sum.inl Sum.inl

lemma AnalyticAt.toBlocks₁₂ {A : E → Matrix (m ⊕ p) (n ⊕ q) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toBlocks₁₂) x :=
  h.matrix_submatrix Sum.inl Sum.inr

lemma AnalyticAt.toBlocks₂₁ {A : E → Matrix (m ⊕ p) (n ⊕ q) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toBlocks₂₁) x :=
  h.matrix_submatrix Sum.inr Sum.inl

lemma AnalyticAt.toBlocks₂₂ {A : E → Matrix (m ⊕ p) (n ⊕ q) F} (h : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).toBlocks₂₂) x :=
  h.matrix_submatrix Sum.inr Sum.inr

end Module
section Mul

variable {R : Type*} [NormedRing R] [NormedAlgebra K R]

lemma AnalyticAt.dotProduct {v w : E → m → R}
    (hv : AnalyticAt K v x) (hw : AnalyticAt K w x) :
    AnalyticAt K (fun y => v y ⬝ᵥ w y) x :=
  Finset.analyticAt_fun_sum _ fun i _ => (hv.pi_apply i).fun_mul (hw.pi_apply i)

lemma AnalyticAt.matrix_mul {A : E → Matrix m n R} {B : E → Matrix n p R}
    (ha : AnalyticAt K A x) (hb : AnalyticAt K B x) :
    AnalyticAt K (fun y => A y * B y) x :=
  analyticAt_matrix_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun k _ => (ha.matrix_apply i k).fun_mul (hb.matrix_apply k j)

lemma AnalyticAt.matrix_mulVec {A : E → Matrix m n R} {v : E → n → R}
    (ha : AnalyticAt K A x) (hv : AnalyticAt K v x) :
    AnalyticAt K (fun y => A y *ᵥ v y) x :=
  .pi fun i =>
    Finset.analyticAt_fun_sum _ fun j _ => (ha.matrix_apply i j).fun_mul (hv.pi_apply j)

lemma AnalyticAt.matrix_vecMul {A : E → Matrix m n R} {v : E → m → R}
    (hv : AnalyticAt K v x) (ha : AnalyticAt K A x) :
    AnalyticAt K (fun y => v y ᵥ* A y) x :=
  .pi fun j =>
    Finset.analyticAt_fun_sum _ fun i _ => (hv.pi_apply i).fun_mul (ha.matrix_apply i j)

lemma AnalyticAt.vecMulVec {v : E → m → R} {w : E → n → R}
    (hv : AnalyticAt K v x) (hw : AnalyticAt K w x) :
    AnalyticAt K (fun y => Matrix.vecMulVec (v y) (w y)) x :=
  analyticAt_matrix_iff.mpr fun i j => (hv.pi_apply i).fun_mul (hw.pi_apply j)

end Mul

section Det

variable [DecidableEq n] {R : Type*} [NormedCommRing R] [NormedAlgebra K R]
variable {A : E → Matrix n n R}

lemma AnalyticAt.matrix_det (ha : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => ha.matrix_apply (σ i) i)

lemma AnalyticAt.matrix_adjugate (ha : AnalyticAt K A x) :
    AnalyticAt K (fun y => (A y).adjugate) x := by
  simp_rw [analyticAt_matrix_iff, adjugate_apply]
  intro i j
  apply AnalyticAt.matrix_det
  rw [analyticAt_matrix_iff]
  intro a b
  simp_rw [updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact ha.matrix_apply a b

lemma AnalyticAt.matrix_inv [CompleteSpace R] (ha : AnalyticAt K A x) (h : IsUnit (A x)) :
    AnalyticAt K (fun y => (A y)⁻¹) x := by
  have hd := (isUnit_iff_isUnit_det _).mp h
  simp_rw [Matrix.inv_def]
  refine AnalyticAt.fun_smul ?_ ha.matrix_adjugate
  exact (analyticAt_inverse hd.unit).comp (f := fun y => (A y).det) ha.matrix_det

end Det

attribute [scoped fun_prop]
  AnalyticAt.matrix_transpose AnalyticAt.matrix_submatrix
  AnalyticAt.fromCols AnalyticAt.fromRows AnalyticAt.fromBlocks
  AnalyticAt.toCols₁ AnalyticAt.toCols₂ AnalyticAt.toRows₁ AnalyticAt.toRows₂
  AnalyticAt.toBlocks₁₁ AnalyticAt.toBlocks₁₂ AnalyticAt.toBlocks₂₁ AnalyticAt.toBlocks₂₂
  AnalyticAt.dotProduct AnalyticAt.matrix_mul AnalyticAt.matrix_mulVec AnalyticAt.matrix_vecMul
  AnalyticAt.vecMulVec AnalyticAt.matrix_det AnalyticAt.matrix_adjugate AnalyticAt.matrix_inv

/-! ## Openness of positivity -/

open Set Filter Topology

lemma posDef_real_iff {A : Matrix n n ℝ} :
    A.PosDef ↔ A.IsSymm ∧ ∀ ⦃x⦄, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x := by
  simp [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]

lemma uniform_posDef {S : Set (Matrix n n ℝ)} (hS : IsCompact S)
    (h : ∀ A ∈ S, A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∃ U, IsOpen U ∧ S ⊆ U ∧
      ∀ A ∈ U, ∀ x, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  have ho : IsOpen {p : (Matrix n n ℝ × ℝ) × (n → ℝ) |
      p.1.2 < p.2 ⬝ᵥ p.1.1 *ᵥ p.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hz : IsCompact ({0} : Set ℝ) := isCompact_singleton
  obtain ⟨V, W, hV, -, hVS, hW, hp⟩ :=
    generalized_tube_lemma (hS.prod hz) (isCompact_sphere 0 1) ho (by
      rintro ⟨⟨A, c⟩, x⟩ ⟨⟨hA, hc⟩, hx⟩
      change c = 0 at hc
      subst c
      exact (posDef_real_iff.mp (h A hA)).2 (by rintro rfl; simp at hx))
  obtain ⟨U, N, hU, hN, hUS, hNZ, huv⟩ := generalized_tube_lemma hS hz hV hVS
  obtain ⟨c, hc, hcN⟩ : ∃ c, 0 < c ∧ c ∈ N :=
    ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds (hNZ rfl)))).exists
  refine ⟨c, hc, U, hU, hUS, fun A hA x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere 0 1 := by simp [y, norm_smul, hx]
  have hcy : c < y ⬝ᵥ A *ᵥ y := @hp ((A, c), y) ⟨huv ⟨hA, hcN⟩, hW hy⟩
  calc
    _ ≤ (y ⬝ᵥ A *ᵥ y) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcy.le (sq_nonneg _)
    _ = (‖x‖ • y) ⬝ᵥ A *ᵥ (‖x‖ • y) := by
      conv_rhs => rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x]

lemma eventually_uniform_posDef {A : Matrix n n ℝ} (h : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in 𝓝 A, ∀ x, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ B *ᵥ x := by
  obtain ⟨c, hc, U, hU, ha, hp⟩ := uniform_posDef (S := {A}) isCompact_singleton (by simpa)
  exact ⟨c, hc, mem_of_superset (hU.mem_nhds (ha rfl)) hp⟩

lemma eventually_posDef {A : Matrix n n ℝ} (h : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsSymm → B.PosDef := by
  obtain ⟨c, hc, he⟩ := eventually_uniform_posDef h
  filter_upwards [he] with B hB hs
  refine posDef_real_iff.mpr ⟨hs, fun x hx => lt_of_lt_of_le ?_ (hB x)⟩
  positivity

end OAI.NumberTheory.Transcendence.MatrixAnalytic
