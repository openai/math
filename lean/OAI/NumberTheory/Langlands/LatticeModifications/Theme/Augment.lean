module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord

/-!
# Record augmentation rate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Filter
open scoped Topology

namespace Theme
variable {I : Type} {S : Theme I}

/-- Convergence of ratios "old unit over new unit", so actual new
readings (normalized per unit) are scaled by this ratio relative
to old readings. -/
def Rate (U : UFrame I) (F : Face) (K : I → Kit)
    (s t : I → Scale) (r : ℝ) :=
  ∀ m : I → Marker,
    (∀ᶠ i in U.f, (m i).For F ∧ (m i).word ⊆ (K i).tokens) →
    Tendsto (fun i => (s i).unit (m i) / (t i).unit (m i)) U.f (𝓝 r)

/-- Horizontal enlargement of records, with slots fixed. -/
structure Records.Augment (U : UFrame I)
    (F : Face) (m : S.Records) (G : Face) (n : S.Records) (r : ℝ) : Prop where
  face : F ⊆ G
  slots : F.slots = G.slots
  enlarges : ∀ᶠ i in U.f, (n i).Enlarges (m i)
  pos : 0 < r
  rate : Rate U F m.kit m.scale n.scale r

end Theme

end OAI.NumberTheory.Langlands.LatticeModifications
