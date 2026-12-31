module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Speech

/-!
# Liftable contexts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {F X Y X' Y' i j : Badges} {H J : Finset Badges}
  {d : Cell Badge}

namespace Liftable
variable (h : Liftable F X H d)
include h

lemma compat : Compatible F d H (H ∪ d.G) :=
  ⟨⟨h.grains,rfl⟩,union_subset h.sub h.fits.grains⟩

lemma start : Raised F d X (X ∪ d.A) := ⟨⟨h.dis,rfl⟩,h.fits⟩

lemma dis_X (m : i ∈ H) : Disjoint X i := (h.apart _ m).mono_left subset_union_left

lemma sub_inc (m : i ∈ H) : i ⊆ F := mem_powerset.mp (h.sub m)

lemma add (a : Raised F d Y Y') (m : i ∈ H) (e : Disjoint Y' i) :
    Raised F d (Y ∪ i) (Y' ∪ i) := by
  refine ⟨⟨disjoint_union_left.mpr ⟨a.cat.disj,(e.mono_left a.cat.right).symm⟩,?_⟩,
    union_subset a.fits.sub (h.sub_inc m),h.fits.grains,
    fun z => disjoint_union_left.mpr ⟨a.fits.apart z,h.cross _ m _ z⟩⟩
  rw [union_assoc,union_comm i,←union_assoc,a.cat.eq]

lemma vertex (m : i ∈ H) : Raised F d (X ∪ i) (X ∪ d.A ∪ i) :=
  h.add h.start m (h.apart _ m)

lemma edge (m : i ∈ H) (n : j ∈ H) (e : Disjoint i j) :
    Raised F d (X ∪ i ∪ j) (X ∪ d.A ∪ i ∪ j) :=
  h.add (h.vertex m) n (disjoint_union_left.mpr ⟨h.apart _ n,e⟩)

end Liftable

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
