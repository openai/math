module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Frame
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Finding a three-dimensional frame
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Module

private theorem split_basis (S : Submodule ℝ (LieAlg G)) (n : ℕ) (hn : finrank ℝ Sᗮ = n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin (finrank ℝ S)) ℝ (LieAlg G),
      (∀ i, b (.inl i) ∈ Sᗮ) ∧ ∀ j, b (.inr j) ∈ S := by
  subst n
  let l := stdOrthonormalBasis ℝ Sᗮ
  let r := stdOrthonormalBasis ℝ S
  let e := Sum.elim (fun i => (l i).1) (fun j => (r j).1)
  have ho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    rintro (i|i) (j|j)
    · simpa using! l.inner_eq_ite i j
    · rw [real_inner_comm, ite_eq_right (by simp)]
      exact (l i).2 _ (r j).2
    · rw [ite_eq_right (by simp)]
      exact (l j).2 _ (r i).2
    · simpa using! r.inner_eq_ite i j
  have he : Submodule.span ℝ (Set.range e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, add_comm, S.finrank_add_finrank_orthogonal]
  refine ⟨.mk ho he.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact ⟨fun i => (l i).2, fun j => (r j).2⟩

variable [IsCompactLie G] {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)}
  (h : Angular J) (hne : J ≠ 0)

omit [IsCompactLie G] in
private theorem rank_eq : finrank ℝ (LinearMap.ker J)ᗮ = finrank ℝ (LinearMap.range J) := by
  have := (LinearMap.ker J).finrank_add_finrank_orthogonal
  have := J.finrank_range_add_finrank_ker
  omega

include h hne

theorem three_le : 3 ≤ finrank ℝ (LinearMap.range J) := by
  let n := finrank ℝ (LinearMap.range J)
  by_contra! hn
  obtain ⟨b,_,hr⟩ := split_basis (LinearMap.ker J) n rank_eq
  have hz (i j k : Fin n) : ⟪b (.inl i), ⁅b (.inl j), b (.inl k)⁆⟫ = 0 := by
    rcases (show i=j ∨ i=k ∨ j=k by omega) with rfl|rfl|rfl
    · rw [← inner_lie, lie_self, inner_zero_left]
    · rw [← lie_skew, inner_neg_right, ← inner_lie, lie_self, inner_zero_left, neg_zero]
    · rw [lie_self, inner_zero_right]
  have hb i : J (b i) = 0 := by
    rcases i with i|i
    · change ∀ k, J (b (.inr k)) = 0 at hr
      have := h.bracket b (b (.inl i))
      rw [Fintype.sum_sum_type] at this
      simpa [Fintype.sum_sum_type, hr, hz] using this
    · exact hr i
  apply hne
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply, ← b.sum_repr' x]
  simp [hb]

/-- If the rank of J is at most three, the angular identity
already gives a Lie subgroup covered by SU₂. -/
theorem exists_frame (hle : finrank ℝ (LinearMap.range J) ≤ 3) :
    Nonempty (Frame J (Fin (finrank ℝ (LinearMap.ker J)))) := by
  obtain ⟨b,hl,hr⟩ := split_basis (LinearMap.ker J) 3
    (rank_eq.trans (hle.antisymm (three_le h hne)))
  exact ⟨{ b := b
           extra_zero := hr
           detects := fun _ x hx i => (real_inner_comm ..).trans (hl i x hx) }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof
