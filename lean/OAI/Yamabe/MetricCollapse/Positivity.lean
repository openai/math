module

public import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.Manifolds.Space.Local

/-!
Compare the varying cometric with the initial positive cometric.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology ContinuousLinearMap
open scoped Yamabe.NormedInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Submodule ℝ E} {s : FamilyField E} {x : E} {p : Prop}

/-- Polynomial scale for frame estimates. -/
def rate (N : ℕ) : ℝ := (1 + (N : ℝ))⁻¹

lemma rate_pos (N : ℕ) : 0 < rate N := by unfold rate; positivity

lemma rate_le_one (N : ℕ) : rate N ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma tendsto_rate : Tendsto rate atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private lemma backgroundTerm_lower (N : ℕ) {K d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ K) (hK : 1 ≤ K) :
    rate N ^ 2 ≤ K ^ 2 * (1 / (1 + N * d) ^ 2) := by
  rw [rate, inv_pow, ← one_div, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_comm K, add_mul, one_mul]
  exact add_le_add hK (mul_le_mul_of_nonneg_left hd' (by positivity))

/-- The Nth cometric dominates the initial cometric through
a polynomial loss `O((N+1)²)`, locally uniformly. -/
lemma LocalDecomposition.lower_bound (h : LocalDecomposition V s x p) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ y in 𝓝 x, ∀ (N : ℕ) (u : E →L[ℝ] ℝ),
      rate N ^ 2 * u (s y 0 1 u) ≤ K ^ 2 * u (s y N 1 u) := by
  induction h with
  | @backgroundTerm x q d _ sd _ _ pq pd =>
    filter_upwards [eventually_gt_atTop (d x), eventually_ge_atTop 1] with K hK hK'
    filter_upwards [sd.continuousAt.eventually (gt_mem_nhds hK), pq, pd] with y hd hq hy N u
    simpa [CometricFamily.backgroundTerm, ← mul_assoc] using
      mul_le_mul_of_nonneg_right (backgroundTerm_lower N hy hd.le hK') (hq.nonneg u)
  | exponentialTerm hv sa sb fa fb pa pb hot =>
    refine Eventually.of_forall fun K => ?_
    filter_upwards [(LocalDecomposition.exponentialTerm hv sa sb fa fb pa pb hot).eventually] with y hy N u
    exact le_trans (by simp [CometricFamily.exponentialTerm])
      (mul_nonneg (sq_nonneg _) ((hy.positiveSemidefinite N zero_le_one).nonneg u))
  | add _ _ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with K hK₁ hK₂
    filter_upwards [hK₁, hK₂] with y hs hr N u
    simpa [mul_add] using add_le_add (hs N u) (hr N u)
  | transfer _ he _ ih =>
    filter_upwards [ih] with K hK
    filter_upwards [he, hK] with y hy hr
    rw [hy]; exact hr

/-- On horizontal covectors, the reverse bound holds without losses. -/
lemma LocalDecomposition.upper_bound (h : LocalDecomposition V s x p) (N : ℕ)
    {u : E →L[ℝ] ℝ} (hu : ∀ v ∈ V, u v = 0) :
    u (s x N 1 u) ≤ u (s x 0 1 u) := by
  induction h with
  | @backgroundTerm x q d _ _ _ _ pq pd =>
    have hd := pd.self_of_nhds
    simpa [CometricFamily.backgroundTerm] using mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le zero_lt_one
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity) :
          1 ≤ 1 + (N : ℝ) * d x) (n := 2)))
      (pq.self_of_nhds.nonneg u)
  | exponentialTerm hv => simp [CometricFamily.exponentialTerm, hu _ hv]
  | add _ _ ih₁ ih₂ => simpa using add_le_add ih₁ ih₂
  | transfer _ he _ ih => rwa [he.eq_of_nhds]

/-- Positivity at N = 0 propagates to every N. -/
lemma LocalDecomposition.positiveDefinite (h : LocalDecomposition V s x p)
    (hh : InitiallyPositive (s x)) (N : ℕ) : (s x N 1).PositiveDefinite where
  symm := (h.positiveSemidefinite N zero_le_one).symm
  pos {u} hu := by
    obtain ⟨K, hK⟩ := h.lower_bound.exists
    have hlo := mul_pos (sq_pos_of_pos (rate_pos N)) (hh.pos_zero.pos hu)
    exact pos_of_mul_pos_right (lt_of_lt_of_le hlo (hK.self_of_nhds N u)) (sq_nonneg K)

lemma LocalDecomposition.eventually_initiallyPositive [FiniteDimensional ℝ E]
    (h : LocalDecomposition V s x p) (hh : InitiallyPositive (s x)) :
    ∀ᶠ y in 𝓝 x, InitiallyPositive (s y) := by
  filter_upwards [h.eventually, (h.smoothAt 0 1).continuousAt.eventually hh.pos_zero.near_pos]
    with y hy hp
  exact ⟨(hy.positiveSemidefinite 0 zero_le_one).symm, hp _⟩

end Yamabe.MetricCollapse

end

end OAI
