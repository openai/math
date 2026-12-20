module
public import OAI.NumberTheory.RankCircuits.Glaze.Lantern
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical

variable {I K : Type*} [Fintype I] [RCLike K]

/-- A matrix factors through its rank many coordinates without large factors. -/
lemma compress {h : ℝ} (hp : 0 ≤ h) (dim : (Nat.card I : ℝ) ≤ exp h) (M : Matrix I I K)
    (hm : ∀ i j, ‖M i j‖ ≤ exp h) :
    ∃ (U V : Matrix I I K) (t : Finset I),
      Guard (h+h+h) U ∧ Guard (h+h+h) V ∧
      (∀ i j, i ∉ t → V i j = 0) ∧ t.card = M.rank ∧ M = U*V := by
  let W := (Matrix.toLpLin 2 2 M).range
  have hr : M.rank = Module.finrank K W := by
    unfold W
    rw [Matrix.toLpLin_eq_toLin]
    exact M.rank_eq_finrank_range_toLin _ _
  obtain ⟨t,-,ht⟩ := Finset.le_card_iff_exists_subset_card.mp
    (by simpa using M.rank_le_card_width : M.rank ≤ (Finset.univ (α := I)).card)
  let b := (stdOrthonormalBasis K W).reindex
    (Fintype.equivOfCardEq (by simpa [hr] using ht.symm) : Fin _ ≃ t)
  let x (j : I) : W := ⟨WithLp.toLp 2 (M.col j), by
    refine ⟨WithLp.toLp 2 (Pi.single j 1), ?_⟩
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_single_one]⟩
  let U := Matrix.of fun i k => if p : k ∈ t then (b ⟨k,p⟩).val i else 0
  let V := Matrix.of fun k j => if p : k ∈ t then b.repr (x j) ⟨k,p⟩ else 0
  have hp2 := add_nonneg hp hp
  refine ⟨U,V,t,Guard.dense ?_ hp2 dim,Guard.dense ?_ hp2 dim,?_,ht,?_⟩
  · intro i k
    simp only [U, Matrix.of_apply]
    split
    · rename_i p
      refine (PiLp.norm_apply_le _ _).trans ?_
      exact (b.orthonormal.norm_eq_one ⟨k,p⟩).le.trans (one_le_exp_iff.mpr hp2)
    · simp [(exp_pos _).le]
  · intro k j
    simp only [V, Matrix.of_apply]
    split
    · refine (PiLp.norm_apply_le _ _).trans ?_
      rw [b.repr.norm_map]
      change ‖(x j).val‖ ≤ _
      rw [EuclideanSpace.norm_eq]
      apply sqrt_le_iff.mpr
      refine ⟨(exp_pos _).le, (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2).trans ?_⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        exp_add, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (dim.trans (by simpa using pow_le_pow_right₀ (one_le_exp_iff.mpr hp) (by decide : 1 ≤ 2)))
        (sq_nonneg _)
    · simp [(exp_pos _).le]
  · intro i j p; simp [V,p]
  · ext i j
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ t)]
    rw [show (∑ k : {k // k ∉ t}, U i k * V k j) = 0 from
      Finset.sum_eq_zero fun k _ => by simp [V,k.prop], add_zero]
    change (x j).val i = _
    conv_lhs => rw [← b.sum_repr (x j)]
    simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr (by ext; simp) fun k _ => by simp [U, V, mul_comm]

/-- Convert arbitrary low-rank residual to a lantern. -/
lemma lantern_of_rank {h δ ε : ℝ} {S : I → I → Prop} (hp : 0 ≤ h)
    (dim : (Nat.card I : ℝ) ≤ exp h) {A B R : Matrix I I K}
    (a : Guard h A) (b : Guard h B) (r : ∀ i j, ‖R i j‖ ≤ exp h)
    (supp : ∀ i j, ¬ S i j → B i j = 0)
    (rank : (R.rank : ℝ) ≤ δ * Nat.card I)
    (err : ∀ i j, ‖(A-B-R) i j‖ ≤ exp ε) : Lantern (h+h+h) δ ε S A := by
  obtain ⟨U,V,t,u,v,z,c,e⟩ := compress hp dim R r
  have h3 : h ≤ h+h+h := by linarith
  refine ⟨a.mono h3,B,U,V,t,b.mono h3,u,v,supp,z, c.symm ▸ rank,?_⟩
  intro i j; rw [tsum_fintype, ← Matrix.mul_apply, ← e]
  exact err i j

end OAI.NumberTheory.RankCircuits.Glaze
