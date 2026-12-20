module

public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Upper semicontinuity for operations on cuts

A monotone map of rank lattices preserving descending limits
is automatically continuous at every point in the one-sided
gap topology.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {L R : Type*} [RankLat L] [RankLat R]

theorem upper_gap {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    (X : L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ Y, gap Y X < δ → gap (f Y) (f X) < ε := by
  by_contra! k
  choose Y hy hk using fun i : ℕ => k ((1:ℝ)/2/2^i) (by positivity)
  let Z i := ⨆ j, Y (i+j)
  have hz : Antitone Z := by
    intro i j hij
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact iSup_le fun r => le_iSup_of_le (k+r) (by rw [add_assoc])
  have le (i) : gap (Z i) X ≤ 1 / 2^i := by
    refine gap_iSup_le _ _ (hasSum_geometric_two' _) (fun j => (hy (i+j)).le.trans_eq ?_)
    rw [pow_add]
    ring


  have hx : (⨅ i, Z i) ≤ X :=
    le_of_gap (le_of_tendsto_of_tendsto' ((tendsto_atTop_iInf hz).gap tendsto_const_nhds)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) le)
  have he : ε ≤ gap (⨅ i, f (Z i)) (f X) :=
    ge_of_tendsto' ((tendsto_atTop_iInf (hm.comp_antitone hz)).gap tendsto_const_nhds)
      (fun i => (hk i).trans (gap_mono_left (hm (le_iSup (fun j => Y (i+j)) 0)) _))
  rw [← h Z hz,gap_eq_zero.mpr (hm hx)] at he
  exact hε.not_ge he

theorem tendsto_gap_upper {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    {ι : Type*} {l : Filter ι} {Y : ι → L} {X : L} (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => gap (f (Y i)) (f X)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,k⟩ := upper_gap hm h X hε
  filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg ..)]
  exact k _ ((gap_le_dist ..).trans_lt hi)

end OAI.NumberTheory.ShaFiniteness
