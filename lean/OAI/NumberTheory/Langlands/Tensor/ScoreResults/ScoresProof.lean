module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Target
public import OAI.NumberTheory.Langlands.Tensor.Price.Law.Placement
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Reduction
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.SectorProof
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Change
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.Tariff.Vec

/-!
# Proof assembly for scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

variable {X K : Type} [Field K] {p : Price X K} {τ}

private theorem realize (hp : p.ScoreLaw τ)
    {α ι} [Finite α] [Fintype ι] {A : Format X α} (S : Letters A ι)
    (d : ι → α → K)
    (hd : ∀ i j k, A.eqAt (S.place i) j k → d i j = d i k)
    (e : ∀ i j, τ.charge (d i j) = S.weight i j)
    (s : Finset ι) (t : α → K) :
    p.eval A (fun j => (∏ i ∈ s, d i j) * t j) =
      p.score A t (fun j => ∑ i ∈ s, S.weight i j) := by
  classical
  induction s using Finset.induction generalizing t with
  | empty => simp [hp.const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    conv_lhs => arg 3; ext j; rw [mul_assoc, mul_left_comm]
    rw [ih (fun j => d i j * t j)]
    refine hp.site_scale _ _ _ (hd i) (.sum fun i _ => .site _ (S.respects i))
      (.sum fun i _ => .site _ (S.respects i)) fun j _ => ?_
    rw [e, Finset.sum_insert hi, WithBot.coe_add]

variable [a : ScoreAPI] [b : PlacementAPI]
include a b

theorem extra (hp : p.Law τ) : Extra p τ where
  realize S t d hd e := realize hp.score S d hd e _ t
  joint := hp.score_convex
  dilate := by intro _ hh _ hr _ _ _ t _ h; exact homogeneous_score hp hh hr t h
  compare hq := hp.score_le_of_ring hq
  sum := by
    intro ι α _ _ _ s hs A hA t σ hσ
    refine (hp.score.sum_le s hs hA t hσ).trans ?_
    have h : 0 ≤ s.card * τ.side := mul_nonneg (by positivity) τ.side_nonneg
    rw [add_mul, one_mul, add_comm (s.card * τ.side), ← add_assoc]
    simpa [soft_const h] using soft_subadd (add_nonneg (hp.width_nonneg s) τ.side_nonneg) h
      (fun k => p.score A (t k) σ) (fun _ => 0)
  matrix := by
    intro h α β γ _ _ _ x C M σ ψ t η hη
    refine hp.score.matrix_le h _ _ _ _ _ (.prod (.single _ _) hη) fun i j k _ => ?_
    refine le_trans ?_ (add_le_add le_rfl (le_ciSup (Set.finite_range _).bddAbove (j,i)))
    rw [add_left_comm, ← WithBot.coe_add]
    exact le_of_eq (congrArg (fun z : ℝ => τ.charge (M j i) + z) (by ring))
  integral := by
    intro h L _ H hH f bound α _ A t ht σ hσ
    apply (hp.score.sector_id _ hσ _).mpr
    intro ι _ _ j
    refine le_trans (add_le_add ?_ le_rfl) ((hH.score.sector_id _ hσ _).mp le_rfl j)
    rw [Price.ind_finprod_comp]
    refine (bound _ _).trans (add_le_of_nonpos_right ?_)
    rw [← Price.ind_finprod_comp, τ.vec_le_nonarch h]
    intro k
    let := Fintype.ofFinite ι
    by_cases hk : k ∈ A.sector j
    · rw [Set.indicator_of_mem hk, finprod_eq_prod_of_fintype, τ.charge_prod]
      apply Finset.sum_nonpos
      intro i _
      rw [τ.charge_le_iff, τ.size_zero]
      exact ht _
    · simp [hk]

theorem of_api : ScoreRules :=
  ⟨sectorLimit_of_score, fun hp => ⟨hp.score, extra hp⟩, scoredReduction_of_score⟩

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
