module

public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Convex generation by indicators

If the closure of a geodesically convex set contains all constants and
the indicator rays, the set is dense. In fact the projection would only
increase pairings with these indicators; the layer formula forces equality.
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Score2

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

lemma sq_dist_ind (a b : L) : dist (ind a) (ind b) ^ 2 = rdist a b := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_eq, pairing_eq, pairing_eq]
  simp [rdist, gap, inf_comm]
  ring

lemma continuous_dilate_ind [MetricSpace L] [RankMetric L] {r : ℝ} (hr : 0 ≤ r) :
    Continuous fun a : L ↦ dilate r (ind a) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_dilate _ _ hr]
  have h := (tendsto_iff_dist_tendsto_zero.mp (continuous_id.tendsto a)).sqrt
  simp only [dist_eq_rdist, ← sq_dist_ind, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at h
  simpa using h.const_mul r

lemma pairing_le_of_ind {x y : Score2 L} (hm : x.mean = y.mean)
    (hi : ∀ i : L, pairing x (ind i) ≤ pairing y (ind i)) (z : Score2 L) :
    pairing x z ≤ pairing y z := by
  obtain ⟨hx, he⟩ := x.l2.pair_by_layer z.l2
  obtain ⟨hy, he'⟩ := y.l2.pair_by_layer z.l2
  rw [pairing_eq, pairing_eq, he, he']
  apply integral_mono hx hy
  intro t
  rw [Score.pairLayer, Score.pairLayer, hm]
  apply sub_le_sub_right
  simpa only [pairing_eq, toScore_ind] using hi (z.ge t)

private lemma le_of_mul_bounded {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t * (a - b) ≤ c) : a ≤ b := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  have hc : 0 ≤ c := by simpa using h 0 le_rfl
  have hh := h ((c + 1) / (a - b)) (by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  linarith

lemma eq_of_dist_le_ind {x y : Score2 L}
    (hc : ∀ r : ℝ, dist y (constant r) ≤ dist x (constant r))
    (hi : ∀ i : L, ∀ r : ℝ, 0 ≤ r →
      dist y (dilate r (ind i)) ≤ dist x (dilate r (ind i))) : x = y := by
  let c := (dist x 0 ^ 2 - dist y 0 ^ 2) / 2
  have h (z) (hz : dist y z ≤ dist x z) : pairing x z - pairing y z ≤ c := by
    simp only [pairing, c]
    linear_combination pow_le_pow_left₀ dist_nonneg hz 2 / 2
  have hm (r : ℝ) : x.mean * r - y.mean * r ≤ c := by
    simpa only [pairing_eq, toScore_constant, Score.pair_constant] using h _ (hc r)
  have hm' : x.mean = y.mean := by
    apply le_antisymm <;> apply le_of_mul_bounded (c := c) <;> intro r _
    · linear_combination hm r
    · linear_combination hm (-r)
  have hp (i : L) : pairing x (ind i) ≤ pairing y (ind i) := by
    refine le_of_mul_bounded (c := c) fun r hr ↦ ?_
    rw [mul_sub, ← pairing_dilate_right _ _ hr, ← pairing_dilate_right _ _ hr]
    exact h _ (hi _ _ hr)
  have he := pairing_le_of_ind hm' hp x
  rw [pairing_self, pairing, dist_comm y x] at he
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  have h0 : dist y 0 ≤ dist x 0 := hc 0
  exact le_antisymm (by linear_combination 2 * he + pow_le_pow_left₀ dist_nonneg h0 2)
    (sq_nonneg _)

theorem dense_of_ind {s : Set (Score2 L)} (hs : GeoConvex s)
    (hc : ∀ r : ℝ, constant r ∈ closure s)
    (hi : ∀ i : L, ∀ r : ℝ, 0 ≤ r → dilate r (ind i) ∈ closure s) :
    Dense s := by
  intro x
  have hp := hs.closure.isGeoProj isClosed_closure.isComplete ⟨_, hc 0⟩ x
  have hd (z) (hz : z ∈ closure s) : dist (geoProj (closure s) x) z ≤ dist x z :=
    hp.dist_le (isGeoProj_self hz)
  rw [eq_of_dist_le_ind (fun r ↦ hd _ (hc r)) (fun i r hr ↦ hd _ (hi i r hr))]
  exact hp.mem

end OAI.NumberTheory.Langlands.Score2

