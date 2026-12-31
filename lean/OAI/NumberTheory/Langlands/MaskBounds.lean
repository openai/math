module

public import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Bounds for masks

Inner and outer approximation by compacta and opens. Also, a partition refining a mask
around a given point controls cells hitting a neighborhood of that point.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {s : Set X}

lemma RegularSet.closure_mass_eq (h : RegularSet μ s) : μ (closure s) = μ s := by
  apply measure_congr
  filter_upwards [show (frontier s)ᶜ ∈ ae μ by simpa [mem_ae_iff] using h.null] with x hx
  apply propext
  exact ⟨fun h => interior_subset (by_contra fun hn => hx ⟨h,hn⟩), fun h => subset_closure h⟩

lemma RegularSet.interior_mass_eq (h : RegularSet μ s) : μ (interior s) = μ s := by
  apply measure_congr
  filter_upwards [show (frontier s)ᶜ ∈ ae μ by simpa [mem_ae_iff] using h.null] with x hx
  apply propext
  exact ⟨fun h => interior_subset h,fun h => by_contra fun hn => hx ⟨subset_closure h,hn⟩⟩

namespace Plaque

lemma outer [μ.OuterRegular] (hs : μ s ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, s ⊆ U ∧ IsOpen U ∧ μ U ≠ ⊤ ∧ μ.real U ≤ μ.real s + ε := by
  obtain ⟨U,h,op,le⟩ := s.exists_isOpen_lt_add hs (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨U,h,op,(le.trans_le le_top).ne,?_⟩
  simpa [Measure.real,ENNReal.toReal_add hs, hε.le] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,by simp⟩) le.le

lemma inner [μ.InnerRegularCompactLTTop] (m : MeasurableSet s) (hs : μ s ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, K ⊆ s ∧ IsCompact K ∧ μ.real s ≤ μ.real K + ε := by
  obtain ⟨K,h,k,le⟩ := m.exists_isCompact_lt_add hs (ENNReal.ofReal_pos.mpr hε).ne'
  have ne := (lt_of_le_of_lt (measure_mono h) (lt_top_iff_ne_top.mpr hs)).ne
  refine ⟨K,h,k,?_⟩
  simpa [Measure.real,ENNReal.toReal_add ne, hε.le] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne,by simp⟩) le.le

omit [MeasurableSpace X] in
lemma eventually_compact {ι : Type*} (l : Filter ι) (P : ι → X → Prop)
    (hs : IsCompact s) (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y ∈ s, P i y := by
  refine hs.induction_on (p := fun t => ∀ᶠ i in l, ∀ y ∈ t, P i y) (by simp)
    (fun _ _ sub h => h.mono fun _ g _ hx => g _ (sub hx))
    (fun _ _ h h' => (h.and h').mono fun _ g _ hx => hx.elim (g.1 _) (g.2 _))
    fun x hx => ?_
  obtain ⟨U,hu,hU⟩ := h x hx
  exact ⟨U,nhdsWithin_le_nhds hu,hU⟩

end Plaque

variable [LocallyCompactSpace X] [T2Space X] [BorelSpace X] [SFinite μ]

lemma Jordan.cell_small (Ω : Jordan μ) {x : X} {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ᶠ p : Finpartition Ω in atBot, ∀ a ∈ p.parts,
      ∀ y ∈ V, y ∈ a → closure (a : Set X) ⊆ U := by
  obtain ⟨W,op,hx,h⟩ := Jordan.exists_open μ hu
  refine ⟨_,op.mem_nhds hx,?_⟩
  filter_upwards [Mask.eventually_decides Ω W] with p hp a ha y hy hy'
  rcases hp a ha with h'|h'
  · exact (closure_mono h').trans h
  · exact (disjoint_left.mp (Jordan.disjoint.mp h') hy' hy).elim

end OAI.NumberTheory.Langlands
