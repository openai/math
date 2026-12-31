module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Hypo

/-! Thin patterns about a point. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Patterns with carrier shrinking towards a point and
height tending to zero uniformly. -/
def thin (x : X) : Filter (Pattern X) :=
  comap hypo (𝓝 (x, (0 : ℝ))).smallSets

theorem eventually_thin {p : Pattern X → Prop} :
    (∀ᶠ H in thin x, p H) ↔
      ∃ s ∈ 𝓝 (x, (0 : ℝ)), ∀ H, H.hypo ⊆ s → p H :=
  ((hasBasis_smallSets _).comap hypo).eventually_iff

theorem thin_hypo {s} (h : s ∈ 𝓝 (x, (0 : ℝ))) :
    ∀ᶠ H in thin x, H.hypo ⊆ s :=
  eventually_thin.mpr ⟨s, h, fun _ k => k⟩

theorem thin_carrier {s} (h : s ∈ 𝓝 x) : ∀ᶠ H in thin x, H.carrier ⊆ s :=
  (thin_hypo (continuous_fst.continuousAt (x := (x, (0 : ℝ))) h)).mono fun _ k _ hy =>
    k (mem_hypo hy)

theorem thin_margin {a : Pattern X} (h : Continuous a.height) (hx : 0 < a x) :
    ∀ᶠ H in thin x, H.Margin a :=
  (thin_hypo ((isOpen_lt continuous_snd (h.comp continuous_fst)).mem_nhds hx)).mono
    fun _ k => margin_iff_hypo.mpr k

theorem thin_height {ε : ℝ} (x : X) (h : 0 < ε) :
    ∀ᶠ H in thin x, ∀ y, H y < ε := by
  filter_upwards [thin_hypo (continuous_snd.continuousAt (x := (x, (0 : ℝ)))
    (gt_mem_nhds h))] with H k y
  by_cases hy : y ∈ H.carrier
  · exact k (mem_hypo hy)
  · rwa [of_notMem hy]

theorem eventually_thin_iff {p : Pattern X → Prop} :
    (∀ᶠ H in thin x, p H) ↔
      ∃ s ∈ 𝓝 x, ∃ ε : ℝ, 0 < ε ∧ ∀ H : Pattern X,
        H.carrier ⊆ s → (∀ y, H y ≤ ε) → p H := by
  constructor
  · intro h
    obtain ⟨s, hs, k⟩ := eventually_thin.mp h
    rw [nhds_prod_eq] at hs
    obtain ⟨u, hu, v, hv, sub⟩ := mem_prod_iff.mp hs
    obtain ⟨a, b, ⟨ha, hb⟩, l⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
    obtain ⟨ε, h0, hε⟩ := exists_between hb
    refine ⟨u, hu, ε, h0, fun H hu bound => k H ?_⟩
    exact fun _ hx => sub ⟨hu hx.1, l ⟨ha.trans_le hx.2.1,
      hx.2.2.trans_lt ((bound _).trans_lt hε)⟩⟩
  · rintro ⟨s, hs, ε, h, k⟩
    filter_upwards [thin_carrier hs, thin_height x h] with H sub bound
    exact k H sub (fun y => (bound y).le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
