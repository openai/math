module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Data.Finsupp.Order

/-!
# Profiles across epochs

A multi-profile is a finitely supported family of profiles, one per epoch.
Use the usual Finsupp operations, e.g. `Finsupp.single`, `.support`, `.mapDomain`.
We provide `.mass`, `.moment`, `.Jordan`, and the L¹ pseudometric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Multi-profile with finitely many epochs. -/
abbrev MP (G ι : Type*) [TopologicalSpace G] [MeasurableSpace G] :=
  ι →₀ Profile G

variable {G ι : Type*} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

def _root_.OAI.NumberTheory.Langlands.Finsupp.mass (f : MP G ι) : ℝ :=
  f.sum fun _ p => p.mass

def _root_.OAI.NumberTheory.Langlands.Finsupp.moment (f : MP G ι) : ℝ :=
  f.sum fun _ p => p.moment

def _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan (f : MP G ι) : Prop :=
  ∀ i, (f i).Jordan


namespace MP

instance : Dist (MP G ι) where
  dist f g := ∑ᶠ i, dist (f i) (g i)

theorem dist_eq_sum {f g : MP G ι} {s : Finset ι}
    (hf : f.support ⊆ s) (hg : g.support ⊆ s) :
    dist f g = ∑ i ∈ s, dist (f i) (g i) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have h1 : i ∉ f.support := fun h => hn (hf h)
  have h2 : i ∉ g.support := fun h => hn (hg h)
  apply hi
  change dist (f i) (g i) = 0
  rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2, dist_self]

/-- L¹ pseudometric. -/
instance : PseudoMetricSpace (MP G ι) where
  dist_self f := by rw [dist_eq_sum (s := f.support) (by rfl) (by rfl)]; simp
  dist_comm f g := by
    change (∑ᶠ i, _) = (∑ᶠ i, _)
    exact finsum_congr fun i => dist_comm (f i) (g i)
  dist_triangle f g h := by
    classical
    let s := f.support ∪ g.support ∪ h.support
    have hf : f.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
    have hg : g.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
    have hh : h.support ⊆ s := Finset.subset_union_right
    rw [dist_eq_sum hf hh, dist_eq_sum hf hg, dist_eq_sum hg hh, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => dist_triangle ..

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
