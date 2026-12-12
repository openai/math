module

public import OAI.NumberTheory.Transcendence.Torsion.Summand
public import OAI.NumberTheory.Transcendence.Geo.Betti.Lattice
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Existence of split lattice coordinates

`Summand.exists_over`: every rational subspace arises from a split summand.
We use bases respecting a lattice from `Geo.Betti.Lattice`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Module

namespace RespectsLattice

variable {R K E : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup E] [Module R E] [Module K E] [IsScalarTower R K E]
  [IsDomain R] [IsFractionRing R K] {L : Submodule R E}
  {m n : Type*}

lemma transition {b : Basis m K E} {c : Basis n K E}
    (hb : RespectsLattice L b) (hc : RespectsLattice L c) :
    ∃ A : Matrix m n R, A.map (algebraMap R K) = b.toMatrix c := by
  choose a ha using fun i j => hb.mem_iff.mp (hc.mem j) i
  exact ⟨Matrix.of a, Matrix.ext ha⟩

omit [Module R E] [IsScalarTower R K E] [IsDomain R] in
lemma transition_mul {b : Basis m K E} {c : Basis n K E} [DecidableEq m] [Fintype n]
    {A : Matrix m n R} (ha : A.map (algebraMap R K) = b.toMatrix c)
    {B : Matrix n m R} (hb : B.map (algebraMap R K) = c.toMatrix b) :
    A * B = 1 := by
  apply Matrix.map_injective (IsFractionRing.injective R K)
  beta_reduce
  rw [Matrix.map_mul, ha, hb, Basis.toMatrix_mul_toMatrix_flip,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma changeBasis [DecidableEq n] [Fintype n] {b c : Basis n K E}
    (hb : RespectsLattice L b) (hc : RespectsLattice L c) :
    ∃ B : GL n R, B.val.map (algebraMap R K) = b.toMatrix c := by
  obtain ⟨A, ha⟩ := hb.transition hc
  obtain ⟨B, hb⟩ := hc.transition hb
  exact ⟨⟨A, B, transition_mul ha hb, transition_mul hb ha⟩, ha⟩

omit [IsDomain R] [IsFractionRing R K] in
lemma isLattice [Finite n] {b : Basis n K E}
    (hb : RespectsLattice L b) : L.IsLattice K := by
  rw [← hb]
  exact ⟨Submodule.fg_span (Set.finite_range _), by rw [Submodule.span_span_of_tower, b.span_eq]⟩

end RespectsLattice

namespace Summand

variable {n : Type*} [DecidableEq n] [Fintype n]

lemma exists_over (V : Submodule ℚ (n → ℚ)) : ∃ W : Summand n, W.over ℚ = V := by
  let b := Pi.basisFun ℚ n
  have hb : RespectsLattice (Submodule.span ℤ (Set.range b)) b := rfl
  obtain ⟨u, f, c, hc, hcV⟩ := exists_respectsLattice_submodule _ hb.isLattice V
  let e := c.indexEquiv b
  obtain ⟨B, hB⟩ := hb.changeBasis (hc.reindex e)
  have hcol i : (B.val.map (Int.castRingHom ℚ)).col (e i) = c i := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hB]
    ext j
    simp [Basis.toMatrix_apply, b]
  let W : Summand n := ⟨B, Finset.univ.image (e ∘ Sum.inl)⟩
  refine ⟨W, ?_⟩
  rw [over_eq_span, ← hcV]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j, (hcol (Sum.inl j)).symm⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, hcol (Sum.inl j)⟩

end Summand

lemma rat_vec_multiple {ι : Type*} [Finite ι] (x : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : ι → ℤ, Int.cast ∘ y = d • x := by
  obtain ⟨d, hd⟩ := ZHat.common_level (fun i => QZ.torsion (QZ.mk (x i)))
  choose y hy using fun i => (QZ.mk_eq_zero (d.val • x i)).mp (by rw [map_nsmul, hd])
  exact ⟨_, d.pos, y, funext hy⟩

lemma rat_matrix_multiple {n m : Type*} [Finite n] [Finite m] (A : Matrix n m ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : Matrix n m ℤ, B.map (Int.castRingHom ℚ) = d • A := by
  obtain ⟨d, hd, y, hy⟩ := rat_vec_multiple (fun ij : n × m => A ij.1 ij.2)
  exact ⟨d, hd, Matrix.of (fun i j => y (i,j)), Matrix.ext (fun i j => congrFun hy (i,j))⟩

namespace Summand

variable {n m : Type*} [DecidableEq n] [Fintype n] [Fintype m]

/-- The columns span the indicated summand up to finite index.
`H` exhibits a multiple of the projector in the column-span. -/
structure FullSpan (A : Matrix n m ℤ) (W : Summand n) (d : ℕ) (H : Matrix m n ℤ) : Prop where
  d_pos : 0 < d
  upper : W.proj * A = A
  lower : A * H = d • W.proj

lemma proj_col_mem (W : Summand n) (j : n) : W.proj.col j ∈ W.over ℤ :=
  show W.Mem _ from funext (fun i => congrArg (fun M => M i j) W.proj_proj)

lemma exists_fullSpan (A : Matrix n m ℤ) : ∃ W d H, FullSpan A W d H := by
  let f := Int.castRingHom ℚ
  obtain ⟨W, hW⟩ := exists_over (A.map f).mulVecLin.range
  have hcol j : A.col j ∈ W.over ℤ := by
    rw [← W.map_mem_over_iff f Int.cast_injective, hW, range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hp j : (W.proj.map f).col j ∈ (A.map f).mulVecLin.range := by
    rw [← hW]
    exact W.map_mem_over f (W.proj_col_mem j)
  choose x hx using fun j => LinearMap.mem_range.mp (hp j)
  let X := Matrix.of (fun i j => x j i)
  have hX : A.map f * X = W.proj.map f := Matrix.ext (fun i j => congrFun (hx j) i)
  obtain ⟨d, hd, H, hH⟩ := rat_matrix_multiple X
  refine ⟨W, d, H, hd, Matrix.ext (fun i j => congrFun (W.mem_over.mp (hcol j)) i), ?_⟩
  suffices (A * H).map f = (d • W.proj).map f from Matrix.map_injective Int.cast_injective this
  rw [Matrix.map_mul, hH, Matrix.mul_smul, hX, Matrix.map_smul f d (map_nsmul f d)]

namespace FullSpan

variable {W : Summand n} {A : Matrix n m ℤ} {d : ℕ} {H : Matrix m n ℤ}
variable (h : FullSpan A W d H) {M : Type*} [AddCommGroup M] {R : Type*} [CommRing R]
include h

lemma mv_mem (x : m → M) : W.Mem (mv A x) := by
  rw [Mem, ← mul_mv, h.upper]

lemma mv_eq {x : n → M} (hx : W.Mem x) :
    mv A (mv H x) = d • x := by
  rw [← mul_mv, h.lower, ← Nat.cast_smul_eq_nsmul ℤ, smul_mv, hx, Nat.cast_smul_eq_nsmul]

lemma col_mem (i : m) : A.col i ∈ W.over ℤ :=
  show W.Mem _ from funext (fun j => congrArg (fun M => M j i) h.upper)

/-- If a submodule contains the columns up to `c`, contains W up to `c*d`. -/
lemma smul_mem (V : Submodule R (n → R)) (c : R)
    (hc : ∀ i, c • (Int.cast ∘ A.col i) ∈ V)
    {x : n → R} (hx : x ∈ W.over R) :
    c • d • x ∈ V := by
  let y := mv H x
  have : d • x = ∑ i : m, y i • (Int.cast ∘ A.col i) := by
    rw [← h.mv_eq hx, ← mv_intCast (R := R)]
    ext
    simp [mv_apply, y, mul_comm]
  rw [this, Finset.smul_sum]
  refine V.sum_mem (fun i _ => ?_)
  rw [smul_comm]
  exact V.smul_mem _ (hc i)

lemma over_eq_span (hd : IsUnit (d : R)) :
    W.over R = Submodule.span R (Set.range (A.map (Int.castRingHom R)).col) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.mp hd
    rw [← one_smul R x, ← hc, mul_smul, Nat.cast_smul_eq_nsmul]
    refine h.smul_mem _ c (fun i => Submodule.smul_mem _ _ ?_) hx
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact W.map_mem_over (Int.castRingHom R) (h.col_mem i)

end FullSpan

end Summand
end OAI.NumberTheory.Transcendence
