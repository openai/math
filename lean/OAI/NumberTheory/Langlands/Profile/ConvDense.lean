module

public import OAI.NumberTheory.Langlands.Profile.ZoomBasic
public import OAI.NumberTheory.Langlands.Profile.Conv

/-! An approximate identity preserving mass and moment. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

open Function
open scoped Pointwise

theorem exists_dual_mass_one {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) :
    ∃ f : Profile G, f.mass = 1 ∧ f.dual = f ∧ support f ⊆ U := by
  have hUi : U⁻¹ ∈ 𝓝 1 :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : TimeGroup G)
  obtain ⟨V, hV, hc, hsub⟩ :=
    exists_mem_nhds_isClosed_subset (inter_mem hK1 (inter_mem hU hUi))
  have hv : IsCompact V := hK.of_isClosed_subset hc (hsub.trans inter_subset_left)
  let f := strip hc.measurableSet (hc.closure_eq.symm ▸ hv) 1
  have hfm : 0 < f.mass := by
    unfold f
    rw [mass_strip, NNReal.coe_one, mul_one]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ hV).ne' hv.measure_lt_top.ne
  let g := f + f.dual
  have hm : 0 < g.mass := by
    unfold g
    rw [mass_add]
    exact add_pos_of_pos_of_nonneg hfm (mass_nonneg _)
  refine ⟨g.mass⁻¹.toNNReal • g, ?_, ?_, ?_⟩
  · rw [mass_smul, Real.coe_toNNReal _ (by positivity), inv_mul_cancel₀ hm.ne']
  · simp [g, add_comm]
  · intro x hx
    by_contra hu
    have hxv : x ∉ V := fun hv ↦ hu (hsub hv).2.1
    have hxvi : x⁻¹ ∉ V := fun hv ↦ hu (by simpa using (hsub hv).2.2)
    apply hx
    simp [smul_apply, g, dual_apply, f, coe_strip, hxv, hxvi]

variable [SecondCountableTopology G]

theorem exists_approx_identity :
    ∃ f : ℕ → Profile G, (∀ n, (f n).mass = 1) ∧ (∀ n, (f n).moment = 1) ∧
      (∀ n, (f n).dual = f n) ∧ (∀ U ∈ 𝓝 1, ∀ᶠ n in atTop, support (f n) ⊆ U) ∧
      (∀ g : Profile G, Tendsto (fun n ↦ (f n).convolve g) atTop (𝓝 g)) ∧
      (∀ g : Profile G, Tendsto (fun n ↦ g.convolve (f n)) atTop (𝓝 g)) := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  choose f hm hd hf using fun n ↦ exists_dual_mass_one (hU.mem n)
  have hs (V) (hV : V ∈ 𝓝 1) : ∀ᶠ n in atTop, support (f n) ⊆ V := by
    obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hf m).trans ((hU.antitone hm).trans hn)
  refine ⟨f, hm, fun n ↦ by rw [← mass_dual, hd, hm], hd, hs, ?_, ?_⟩
  all_goals
    intro g
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨V, hV, h⟩ := exists_nhds_convolve_dist_le g (half_pos hε)
    filter_upwards [hs V hV] with n hn
    specialize h _ (hm n) hn
  · exact h.1.trans_lt (half_lt_self hε)
  · exact h.2.trans_lt (half_lt_self hε)

theorem exists_jordan_approx (f : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Profile G, g.Jordan ∧ g.mass = f.mass ∧ g.moment = f.moment ∧ dist g f < ε := by
  obtain ⟨e, hm, ht, _, _, hc, _⟩ := exists_approx_identity (G := G)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hc f) ε hε).exists
  exact ⟨_, jordan_convolve .., by simp [hm], by simp [ht], hn⟩

theorem dense_jordan : Dense {f : Profile G | f.Jordan} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g, hg, _, _, h⟩ := exists_jordan_approx f hε
  exact ⟨_, hg, by rwa [dist_comm]⟩

end Profile

end OAI.NumberTheory.Langlands
