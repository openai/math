module

public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! # Cover approximation from below -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Set Filter TopologicalSpace TimeGroup
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]

/-- Approximate using a class closed under finite maxima, with evidence
near each point (a.e.). The local evidence can be restricted to a
superlevel set so even discontinuous profiles are handled. -/
theorem cover_below (p : Profile G) (P : Profile G → Prop) (hz : P 0)
    (hs : ∀ {a b}, P a → P b → P (a ⊔ b))
    (h : ∀ᵐ z ∂kappa G, ∀ t, 0 ≤ t → t < p z →
      ∃ b ≤ p, P b ∧ ∃ s < p z, ∃ u > t, ∀ᶠ y in 𝓝 z, s < p y → u ≤ b y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b ≤ p, P b ∧ p.mass - b.mass < ε := by
  classical
  let U (b : Profile G) := interior {w : TimeGroup G × ℝ × ℝ |
      w.2.1 = p w.1 → w.2.2 < b w.1}
  obtain ⟨T, ht, htc, eq⟩ := isOpen_biUnion_countable {b | b ≤ p ∧ P b} U
    (fun _ _ => isOpen_interior)
  let := htc.to_subtype
  let u (s : Finset T) := s.sup (fun i => i.1)
  have hu (s) : u s ≤ p := Finset.sup_le (fun i _ => (ht i.2).1)
  have hp (s) : P (u s) := by
    induction s using Finset.induction with
    | empty => simp only [u, Finset.sup_empty]; exact hz
    | @insert i s _ ih =>
      unfold u; rw [Finset.sup_insert]
      exact hs (ht i.2).2 ih
  have H : Tendsto u atTop (𝓝 p) := by
    refine tendsto_of_dominated p ?_ (Eventually.of_forall hu)
    filter_upwards [h] with z h
    refine tendsto_order.mpr
      ⟨?_, fun t h => Eventually.of_forall fun s => (hu s z).trans_lt h⟩
    intro t htt
    rcases lt_or_ge t 0 with ht₀|ht₀
    · exact Eventually.of_forall fun _ => ht₀.trans_le (nonneg ..)
    have hin : (z, p z, t) ∈ ⋃ b ∈ T, U b := by
      obtain ⟨b, hb, hpb, s, hs, q, hq, g⟩ := h t ht₀ htt
      rw [eq]
      refine mem_biUnion ⟨hb,hpb⟩ (mem_interior_iff_mem_nhds.mpr ?_)
      have hf := continuous_fst.continuousAt (x := (z,p z,t))
      have hg := continuous_snd.continuousAt (x := (z,p z,t))
      filter_upwards [hf.eventually g, hg.fst.eventually (lt_mem_nhds hs),
        hg.snd.eventually (gt_mem_nhds hq)] with w g h1 h2
      exact fun e => h2.trans_le (g (h1.trans_eq e))
    obtain ⟨b,hb, k⟩ := mem_iUnion₂.mp hin
    have hbz := interior_subset k rfl
    let i : T := ⟨b,hb⟩
    filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
    have : b ≤ u s := Finset.le_sup (f := fun i : T => i.1) (hs (Finset.mem_singleton_self i))
    exact hbz.trans_le (this z)
  obtain ⟨s, e⟩ := (Metric.tendsto_nhds.mp H ε he).exists
  refine ⟨_, hu s, hp s, ?_⟩
  rwa [dist_eq_mass_sup_sub_inf, sup_eq_right.mpr (hu s), inf_eq_left.mpr (hu s)] at e

theorem cover_by_layers (p : Profile G) (P : Profile G → Prop) (hz : P 0)
    (hs : ∀ {a b}, P a → P b → P (a ⊔ b))
    (h : ∀ (U : Cell G) {t : ℝ}, 0 < t → U.layer t ≤ p → P (U.layer t))
    {ε : ℝ} (he : 0 < ε) :
    ∃ b ≤ p, P b ∧ p.mass - b.mass < ε := by
  refine p.cover_below P hz hs (Eventually.of_forall ?_) he
  intro z t ht htt
  obtain ⟨s, hts, hs⟩ := exists_between htt
  have hs₀ := ht.trans_lt hts
  let U : Cell G := {
    carrier := {z | s < p z}
    measurableSet := measurableSet_lt measurable_const p.measurable
    compact := IsCompact.of_isClosed_subset p.hasCompactSupport isClosed_closure
      (closure_mono fun z (hz : s < p z) => (hs₀.trans hz).ne') }
  have hle : U.layer s ≤ p := Cell.layer_le.mpr fun _ (h : s < _) => h.le
  exact ⟨_, hle, h U hs₀ hle, s, hs, s, hts,
    Eventually.of_forall fun _ k => (Cell.layer_mem' (U := U) k hs₀.le).ge⟩

end OAI.NumberTheory.Langlands.Profile
