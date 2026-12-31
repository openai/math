module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.UpperRam

/-!
# Upper groups on fixed Lie levels
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Filter

/-- The upper groups act trivially from some point on, in any fixed Lie
projection. -/
lemma UpperRam.eventually_lie
    {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
    {G : Type*} [Group G] [TopologicalSpace G] [IsLie G]
    (f : W →ₜ* G) :
    ∀ᶠ r in atTop, ∀ w ∈ ram (W := W) r, f w = 1 := by
  obtain ⟨U,hU,h⟩ := IsLie.nss_zpow G
  rw [← map_one f] at hU
  filter_upwards [eventually_ram_subset W ((map_continuous f).continuousAt hU)] with r hr w hw
  exact h _ fun n => by rw [← map_zpow]; exact hr ((ram _).zpow_mem hw n)

end OAI.NumberTheory.Langlands
