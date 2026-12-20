module
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank

/-!
## Low rank via a shared interpolation space

For an evaluation matrix `V`, we have a pair of maps `src`, `dst` from a
space `E` of small dimension, producing all columns of `I` and `V` in
tandem. Suppose we have more elements of `E`, on which `src` is tiny
and `dst` is close to the columns of a matrix `O`. Then `O` has low rank
up to small error. We also accommodate exceptional rows and columns.

We will use this with `E` an enlarged-degree space of forms, and `O`
the off-block part of `V`.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc

open Matrix Finset Module Classical

variable {ι : Type*} [Fintype ι]

private lemma repair (O F : Matrix ι ι ℂ) (b : Finset ι) :
    ∃ G : Matrix ι ι ℂ, G.rank ≤ 2 * #b + F.rank ∧
      (∀ i ∉ b, ∀ j ∉ b, G i j = F i j) ∧
      (∀ i j, i ∈ b ∨ j ∈ b → G i j = O i j) := by
  let H := Matrix.of fun i j => if i ∈ b then O i j else F i j
  let G := Matrix.of fun i j => if j ∈ b then O i j else H i j
  have h₁ := OAI.NumberTheory.ShaFiniteness.Jets.rank_same_rows H F b (fun i hi j => if_neg hi)
  have h₂ := OAI.NumberTheory.ShaFiniteness.Jets.rank_same_rows Gᵀ Hᵀ b (fun j hj i => if_neg hj)
  rw [rank_transpose, rank_transpose] at h₂
  refine ⟨G, by omega, fun i hi j hj => by simp [G, H, hi, hj], ?_⟩
  rintro i j (h|h) <;> simp [G, H, h]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι]
  (V : Matrix ι ι ℂ) (src dst : E →ₗ[ℂ] (ι → ℂ))
  (hri : ∀ j, ∃ e, src e = Pi.single j 1 ∧ dst e = V.col j)

include hri

lemma kernel_rank (f : ι → E) :
    Fintype.card ι + (Matrix.of fun i j => dst (f j) i - (V *ᵥ src (f j)) i).rank ≤
      finrank ℂ E := by
  choose r hrs hrd using hri
  let extend (x : ι → ℂ) := ∑ i, x i • r i
  have hs x : src (extend x) = x := by
    ext
    simp [extend, hrs, Pi.single_apply]
  have hd x : dst (extend x) = V *ᵥ x := by
    ext
    simp [extend, hrd, Matrix.mulVec, dotProduct, mul_comm]
  have hsurj : src.range = ⊤ := Submodule.eq_top_iff'.mpr fun x => ⟨_, hs x⟩
  rw [rank_eq_finrank_span_cols, ← src.finrank_range_add_finrank_ker, hsurj]
  apply Nat.add_le_add (by simp)
  refine le_trans ?_ (Submodule.finrank_map_le dst src.ker)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine ⟨f j - extend (src (f j)), by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hs, sub_self], ?_⟩
  rw [map_sub, hd]
  rfl

/-- Displacement rank criterion. Bounds under an arbitrary complex embedding. -/
lemma approx (O : Matrix ι ι ℂ) (e : ℂ →+* ℂ) {ε δ : ℝ}
    (hdim : (finrank ℂ E : ℝ) ≤ (1 + ε / 2) * Fintype.card ι)
    (b : Finset ι) (hb : (#b : ℝ) ≤ ε / 4 * Fintype.card ι)
    (hδ : 0 ≤ δ) (W : ι → ι → ℝ) (hV : ∀ i j, ‖e (V i j)‖ ≤ W i j)
    (f : ι → E)
    (hs : ∀ j ∉ b, ∀ i, ‖e (src (f j) i)‖ ≤ δ)
    (hw : ∀ j ∉ b, ∀ k, src (f j) k ≠ 0 → ∀ i, W i k ≤ W i j)
    (hd : ∀ i ∉ b, ∀ j, ‖e (O i j - dst (f j) i)‖ ≤ W i j * δ) :
    ∃ G : Matrix ι ι ℂ,
      (G.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖e (O i j) - G i j‖ ≤ W i j * ((Fintype.card ι + 1 : ℝ) * δ) := by
  let F := Matrix.of fun i j => dst (f j) i - (V *ᵥ src (f j)) i
  obtain ⟨G,hr,hFG,hGO⟩ := repair O F b
  refine ⟨G.map e, ?_, fun i j => ?_⟩
  · rw [OAI.NumberTheory.ShaFiniteness.Jets.rank_map]
    have h₁ : (Fintype.card ι : ℝ) + F.rank ≤ finrank ℂ E := by
      exact_mod_cast kernel_rank V src dst hri f
    have h₂ : (G.rank : ℝ) ≤ 2 * #b + F.rank := by exact_mod_cast hr
    linarith
  · rw [Matrix.map_apply]
    have hw0 : 0 ≤ W i j := (norm_nonneg _).trans (hV i j)
    by_cases hn : i ∈ b ∨ j ∈ b
    · rw [hGO i j hn, sub_self, norm_zero]
      positivity
    obtain ⟨hi,hj⟩ := not_or.mp hn
    rw [hFG i hi j hj]
    unfold F
    rw [Matrix.of_apply, ← map_sub, sub_sub_eq_add_sub, add_sub_right_comm, map_add]
    apply (norm_add_le ..).trans
    have hm : ‖e ((V *ᵥ src (f j)) i)‖ ≤ Fintype.card ι * (W i j * δ) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine norm_sum_le_of_le _ ?_
      intro k _
      rw [map_mul, norm_mul]
      by_cases h : src (f j) k = 0
      · rw [h, map_zero, norm_zero, mul_zero]
        exact mul_nonneg hw0 hδ
      exact mul_le_mul ((hV ..).trans (hw j hj k h i)) (hs j hj k) (norm_nonneg _) hw0
    linarith [hd i hi j]

end SAV.MX.Loc
