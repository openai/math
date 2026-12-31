module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Voice

/-!
# Gain API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal
open scoped Topology

variable {I : Type*} (U : UFrame I) (m : I → ℝ)

lemma gain_tendsto (a : I → ℝ) :
    Tendsto (fun i => ENNReal.ofReal (a i / max (m i) 0)) U.f (𝓝 (gain U m a)) :=
  (U.ultra.map (fun i => ENNReal.ofReal (a i / max (m i) 0))).le_nhds_lim

@[simp]
lemma gain_zero : gain U m (fun _ => 0) = 0 :=
  tendsto_nhds_unique (gain_tendsto ..) (by simp)

variable {U} {a b : I → ℝ}

lemma gain_mono (h : a ≤ᶠ[U.f] b) : gain U m a ≤ gain U m b :=
  le_of_tendsto_of_tendsto (gain_tendsto ..) (gain_tendsto ..)
    (h.mono fun _ hi => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hi (le_max_right _ _)))

lemma gain_congr (h : a =ᶠ[U.f] b) : gain U m a = gain U m b :=
  le_antisymm (gain_mono m h.le) (gain_mono m h.ge)

lemma gain_meter {r : I → ℝ} (h : m =ᶠ[U.f] r) : gain U m a = gain U r a :=
  tendsto_nhds_unique_of_eventuallyEq (gain_tendsto ..) (gain_tendsto ..)
    (by filter_upwards [h] with i hi using by simp [hi])

lemma gain_add_le : gain U m (fun i => a i + b i) ≤ gain U m a + gain U m b := by
  refine le_of_tendsto_of_tendsto' (gain_tendsto ..) ((gain_tendsto ..).add (gain_tendsto ..))
    (fun i => ?_)
  rw [add_div]
  exact ENNReal.ofReal_add_le

lemma gain_add (ha : ∀ᶠ i in U.f, 0 ≤ a i) (hb : ∀ᶠ i in U.f, 0 ≤ b i) :
    gain U m (fun i => a i + b i) = gain U m a + gain U m b := by
  refine tendsto_nhds_unique_of_eventuallyEq (gain_tendsto ..)
    ((gain_tendsto ..).add (gain_tendsto ..)) ?_
  filter_upwards [ha, hb] with i h k
  rw [add_div]
  exact ENNReal.ofReal_add (div_nonneg h (le_max_right ..)) (div_nonneg k (le_max_right ..))

lemma gain_sum {J : Type*} {s : Finset J} {a : J → I → ℝ}
    (h : ∀ᶠ i in U.f, ∀ j ∈ s, 0 ≤ a j i) :
    gain U m (fun i => ∑ j ∈ s, a j i) = ∑ j ∈ s, gain U m (a j) := by
  refine tendsto_nhds_unique_of_eventuallyEq (gain_tendsto ..)
    (tendsto_finsetSum _ (fun _ _ => gain_tendsto ..)) ?_
  filter_upwards [h] with i hi
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  exact ENNReal.ofReal_sum_of_nonneg (fun j hj => div_nonneg (hi j hj) (le_max_right ..))

variable {m}

lemma gain_tendsto' (hm : ∀ᶠ i in U.f, 0 < m i) (a : I → ℝ) :
    Tendsto (fun i => ENNReal.ofReal (a i / m i)) U.f (𝓝 (gain U m a)) :=
  (gain_tendsto ..).congr' (by filter_upwards [hm] with i hi using by rw [max_eq_left hi.le])


lemma gain_le_iff (hm : ∀ᶠ i in U.f, 0 < m i) {c : ℝ} (hc : 0 ≤ c) :
    gain U m a ≤ ENNReal.ofReal c ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, a i ≤ (c + ε) * m i := by
  constructor
  · intro h ε he
    have h' := (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hc he)).2
      (lt_add_of_pos_right c he)
    filter_upwards [hm, (gain_tendsto' hm a).eventually_le_const (h.trans_lt h')] with i hi k
    exact (div_le_iff₀ hi).mp ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hc he.le)).mp k)
  · intro h
    have ht : Tendsto (fun ε => c + ε) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      rw [show 𝓝 c = 𝓝 (c + 0) by simp]
      exact tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    refine ge_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    refine le_of_tendsto (gain_tendsto' hm _) ?_
    filter_upwards [hm, h ε he] with i hi k using ENNReal.ofReal_le_ofReal ((div_le_iff₀ hi).mpr k)

lemma gain_const_mul_meter (hm : ∀ᶠ i in U.f, 0 < m i) (c : ℝ) :
    gain U m (fun i => c * m i) = ENNReal.ofReal c :=
  tendsto_nhds_unique_of_eventuallyEq (gain_tendsto' hm _) tendsto_const_nhds
    (hm.mono fun i hi => by simp only [mul_div_cancel_right₀ _ hi.ne'])

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
