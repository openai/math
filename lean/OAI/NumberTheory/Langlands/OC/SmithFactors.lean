module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Triangular pivot factorization

For a normed field. Over a nonarchimedean normed field this gives
elementary divisors. We also record a square minor realizing their product.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open Matrix

variable {K m n : Type} [NormedField K]

structure PivotCols (m K : Type) [NormedField K] (r : ℕ) where
  mat : Matrix m (Fin r) K
  bound : ∀ i j, ‖mat i j‖ ≤ 1
  piv : Fin r → m
  unimod : (mat.submatrix piv id).det = 1

/-- Thin Smith form. Interpreted for ultrametric K:
`S` and `T` are integral matrices containing full-rank unit minors,
so each extends with basis vectors to an invertible integral matrix
with integral inverse. Thus `d` gives nonzero elementary divisors,
not requiring any ordering. -/
structure SmithFactors (M : Matrix m n K) where
  r : ℕ
  d : Fin r → K
  nz : ∀ i, d i ≠ 0
  S : PivotCols m K r
  T : PivotCols n K r
  eqn : S.mat * diagonal d * T.matᵀ = M

theorem SmithFactors.det (M : Matrix m n K) (f : SmithFactors M) :
    (M.submatrix f.S.piv f.T.piv).det = ∏ i, f.d i := by
  let U := f.S.mat.submatrix f.S.piv id
  let V := f.T.mat.submatrix f.T.piv id
  have h : M.submatrix f.S.piv f.T.piv = U * diagonal f.d * Vᵀ := by
    exact congrArg (fun A ↦ A.submatrix f.S.piv f.T.piv) f.eqn.symm
  rw [h, det_mul, det_mul, det_transpose, det_diagonal, f.S.unimod, f.T.unimod, one_mul, mul_one]

namespace PivotCols
variable {r : ℕ}

private def nil : PivotCols m K 0 :=
  ⟨0, fun _ j ↦ j.elim0, Fin.elim0, by simp⟩

private def cons (A : PivotCols m K r) (v : m → K) (h : ∀ i, ‖v i‖ ≤ 1)
    (x : m) (hx : v x = 1) (z : ∀ j, A.mat x j = 0) : PivotCols m K (r+1) where
  mat := of fun i ↦ Fin.cons (v i) (A.mat i)
  bound i j := by
    cases j using Fin.cases
    · simpa using h i
    · simpa using A.bound i _
  piv := Fin.cons x A.piv
  unimod := by
    let M := (of fun i ↦ Fin.cons (v i) (A.mat i)).submatrix (Fin.cons x A.piv) id
    have g : M.submatrix Fin.succ (0 : Fin (r+1)).succAbove = A.mat.submatrix A.piv id := by
      ext; simp [M]
    change M.det = _
    have d (j : Fin r) : M 0 j.succ = 0 := by simp [M, z]
    have e : M 0 0 = 1 := by simp [M, hx]
    rw [det_succ_row_zero, Fin.sum_univ_succ, g, A.unimod, e]
    simp [d]
end PivotCols

namespace SmithFactors

private def Ready {M : Matrix m n K} (f : SmithFactors M) : Prop :=
  (∀ i, (∀ j, M i j = 0) → ∀ j, f.S.mat i j = 0) ∧
  ∀ j, (∀ i, M i j = 0) → ∀ i, f.T.mat j i = 0

private theorem step {M N : Matrix m n K} (x : m) (y : n)
    (nz : M x y ≠ 0) (bd : ∀ i j, ‖M i j‖ ≤ ‖M x y‖)
    (h : ∀ i j, N i j = M i j - M i y / M x y * M x j)
    (f : SmithFactors N) (hf : Ready f) :
    ∃ g : SmithFactors M, Ready g := by
  let v i := M i y / M x y
  let w j := M x j / M x y
  have cheap i j : ‖M i j / M x y‖ ≤ 1 := by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr nz)).mpr (bd i j)
  let S := f.S.cons v (fun i ↦ cheap i y) x (div_self nz)
    (hf.1 x (fun j ↦ by rw [h, div_self nz, one_mul, sub_self]))
  let T := f.T.cons w (cheap x) y (div_self nz)
    (hf.2 y (fun i ↦ by rw [h, div_mul_cancel₀ _ nz, sub_self]))
  let d : Fin (f.r + 1) → K := Fin.cons (M x y) f.d
  have hn (i) : d i ≠ 0 := by
    cases i using Fin.cases
    · exact nz
    · simpa [d] using f.nz _
  have g : S.mat * diagonal d * T.matᵀ = M := by
    ext i j
    rw [mul_apply, Fin.sum_univ_succ]
    have e := congrArg (fun A ↦ A i j) f.eqn
    rw [mul_apply] at e
    simp only [S, T, PivotCols.cons, d, mul_diagonal, transpose_apply,
      of_apply, Fin.cons_zero, Fin.cons_succ] at e ⊢
    rw [e, h]
    have z : M x y * w j = M x j := mul_div_cancel₀ _ nz
    rw [mul_assoc, z, add_sub_cancel]
  refine ⟨⟨_, d, hn, S, T, g⟩, ?_, ?_⟩
  · intro i hi k
    change S.mat i k = _
    have hi' := hf.1 i (fun j ↦ by simp [h, hi])
    cases k using Fin.cases <;> simp [S, PivotCols.cons, v, hi, hi']
  · intro j hj k
    change T.mat j k = _
    have hj' := hf.2 j (fun i ↦ by simp [h, hj])
    cases k using Fin.cases <;> simp [T, PivotCols.cons, w, hj, hj']

variable [Fintype m] [Fintype n]

private theorem make (s : Finset m) (M : Matrix m n K) (h : ∀ i ∉ s, ∀ j, M i j = 0) :
    ∃ f : SmithFactors M, Ready f := by
  classical
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases z : ∀ i j, M i j = 0
    · have g : M = 0 := by ext; exact z ..
      subst M
      refine ⟨⟨0, Fin.elim0, fun i ↦ i.elim0, .nil, .nil, ?_⟩,
        fun _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
      ext; simp [mul_apply]
    push Not at z
    obtain ⟨i, j, z⟩ := z
    obtain ⟨⟨x,y⟩, _, b⟩ := Finset.exists_max_image Finset.univ
      (fun p : m × n ↦ ‖M p.1 p.2‖) ⟨(i,j), Finset.mem_univ _⟩
    have bd i j := b (i,j) (Finset.mem_univ _)
    have nz : M x y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr z).trans_le (bd i j))
    have hx : x ∈ s := by_contra fun q ↦ nz (h x q y)
    let N := of fun i j ↦ M i j - M i y / M x y * M x j
    have u i (hi : i ∉ s.erase x) j : N i j = 0 := by
      by_cases e : i = x
      · simp [N, e, nz]
      · simp [N, h i (fun q ↦ hi (Finset.mem_erase.mpr ⟨e,q⟩))]
    obtain ⟨f,hf⟩ := ih _ (Finset.erase_ssubset hx) N u
    exact step x y nz bd (fun _ _ ↦ rfl) f hf

instance (M : Matrix m n K) : Nonempty (SmithFactors M) :=
  (make Finset.univ M (by simp)).nonempty

end SmithFactors

section
variable [Fintype n] [DecidableEq n]
  {A : Matrix n n K} {t : ℝ}

private theorem signed_le (h : ∀ i j, ‖A i j‖ ≤ t) (σ : Equiv.Perm n) :
    ‖((σ.sign : ℤ) : K) * ∏ i, A (σ i) i‖ ≤ t ^ Fintype.card n := by
  have u : ‖((σ.sign : ℤ) : K)‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with e|e <;> simp [e]
  rw [norm_mul, norm_prod, u, one_mul]
  calc _ ≤ ∏ _i : n, t := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ h _ _)
       _ = _ := by simp

theorem norm_det_all (h : ∀ i j, ‖A i j‖ ≤ t) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * t ^ Fintype.card n := by
  rw [det_apply']
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun _ _ ↦ signed_le h _)).trans
  simp [Fintype.card_perm]

variable [IsUltrametricDist K]

theorem norm_det_ultra (h : ∀ i j, ‖A i j‖ ≤ t) : ‖A.det‖ ≤ t ^ Fintype.card n := by
  rw [det_apply']
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
    (fun _ _ ↦ signed_le h _)

private theorem adj_bound (h : ∀ i j, ‖A i j‖ ≤ 1) (i j) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [← one_pow (Fintype.card n), adjugate_apply]
  apply norm_det_ultra
  intro i' j'
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split <;> simp
  · exact h _ _
end

variable [Fintype m] [Fintype n] [IsUltrametricDist K]

theorem PivotCols.left {r : ℕ} (A : PivotCols m K r) :
    ∃ B, (∀ i j, ‖B i j‖ ≤ 1) ∧ (B : Matrix (Fin r) m K) * A.mat = 1 := by
  classical
  let U := A.mat.submatrix A.piv id
  let P := (1 : Matrix m m K).submatrix A.piv id
  have q : P * A.mat = U :=
    congrArg (fun L : Matrix m (Fin r) K ↦ L.submatrix A.piv id)
      (Matrix.one_mul A.mat)
  refine ⟨U.adjugate * P, ?_, ?_⟩
  · intro i j
    rw [mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg one_pos.le
    intro k _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (adj_bound (fun _ _ ↦ A.bound _ _) i k)).trans ?_
    unfold P
    rw [submatrix_apply, one_apply]
    split <;> simp
  · rw [Matrix.mul_assoc, q, adjugate_mul, A.unimod, one_smul]

variable {M : Matrix m n K}
theorem SmithFactors.back (f : SmithFactors M) :
    ∃ Q : Matrix (Fin f.r) m K, ∃ P : Matrix n (Fin f.r) K,
      (∀ i j, ‖Q i j‖ ≤ 1) ∧ (∀ i j, ‖P i j‖ ≤ 1) ∧
      Q * M * P = diagonal f.d := by
  obtain ⟨Q,q,h⟩ := f.S.left
  obtain ⟨Pt,p,g⟩ := f.T.left
  refine ⟨Q, Ptᵀ, q, fun i j ↦ p j i, ?_⟩
  calc
    _ = Q * (f.S.mat * diagonal f.d * f.T.matᵀ) * Ptᵀ := by rw [f.eqn]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
      Matrix.mul_assoc, ← transpose_mul, g, transpose_one, Matrix.mul_one]

theorem SmithFactors.rank (f : SmithFactors M) : M.rank = f.r := by
  classical
  have e : M.rank = (diagonal f.d).rank := by
    apply le_antisymm
    · calc
        _ = (f.S.mat * diagonal f.d * f.T.matᵀ).rank := by rw [f.eqn]
        _ ≤ _ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    · obtain ⟨Q,P,_,_,h⟩ := f.back
      rw [← h]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  simpa [rank_diagonal, f.nz] using e

/-- Rank preserved under field embedding (here target ultrametric).
Apply factorization over the smaller field. -/
theorem rank_embed_ultra {F : Type} [Field F] (σ : F →+* K) (A : Matrix m n F) :
    (A.map σ).rank = A.rank := by
  classical
  let := NormedField.induced F K σ σ.injective
  have : IsUltrametricDist F := ⟨fun x y z ↦ IsUltrametricDist.dist_triangle_max (σ x) (σ y) (σ z)⟩
  obtain ⟨f⟩ := (inferInstance : Nonempty (SmithFactors A))
  have e : (A.map σ).rank = ((diagonal f.d).map σ).rank := by
    apply le_antisymm
    · calc
        _ = ((f.S.mat * diagonal f.d * f.T.matᵀ).map σ).rank := by rw [f.eqn]
        _ ≤ _ := by
          rw [Matrix.map_mul, Matrix.map_mul]
          exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    · obtain ⟨Q,P,_,_,h⟩ := f.back
      rw [← h, Matrix.map_mul, Matrix.map_mul]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  have d : (diagonal f.d).map σ = diagonal (fun i ↦ σ (f.d i)) := by
    ext; simp [diagonal_apply, apply_ite σ]
  rw [e,d,rank_diagonal,f.rank]
  simp [f.nz]

end OAI.NumberTheory.Langlands.OC
