module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sequences

/-!
# Projecting closed relations

`HasCompactBounds R` says that when `x` varies in a sufficiently small neighborhood,
all `y` satisfying `R x y` lie in one compact set. This condition makes the projection
of a closed relation closed. If the second space is first-countable, we can also
extract convergent subsequences of witnesses.
-/

@[expose] public section
namespace OAI.Topology

open Filter Set _root_.Topology TopologicalSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The second coordinates of the relation are limited to a compact set, locally in the
first coordinate. -/
def HasCompactBounds (R : X → Y → Prop) : Prop :=
  ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ᶠ u in 𝓝 x, ∀ y, R u y → y ∈ K

namespace HasCompactBounds
variable {R S : X → Y → Prop}

theorem mono (h : HasCompactBounds R) (hs : ∀ ⦃x y⦄, S x y → R x y) : HasCompactBounds S := by
  intro x
  obtain ⟨K, hc, hx⟩ := h x
  exact ⟨K, hc, hx.mono fun _ ha y hy => ha y (hs hy)⟩

theorem comp (h : HasCompactBounds R) {f : Z → X} (hf : Continuous f) :
    HasCompactBounds fun z y => R (f z) y := by
  intro z
  obtain ⟨K, hc, hx⟩ := h (f z)
  exact ⟨K, hc, (hf.tendsto z).eventually hx⟩

theorem of_compact [WeaklyLocallyCompactSpace X]
    (h : ∀ ⦃K : Set X⦄, IsCompact K → IsCompact {y | ∃ x ∈ K, R x y}) :
    HasCompactBounds R := by
  intro x
  obtain ⟨K, hc, hx⟩ := exists_compact_mem_nhds x
  exact ⟨_, h hc, eventually_mem_set.mpr hx |>.mono fun u hu _ hy => ⟨u, hu, hy⟩⟩

theorem isClosed_exists (h : HasCompactBounds R) (hc : IsClosed {p : X × Y | R p.1 p.2}) :
    IsClosed {x | ∃ y, R x y} := by
  constructor
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, hK, hb⟩ := h x
  obtain ⟨u, v, hu, -, hxu, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hK hc.isOpen_compl
    (by rintro ⟨a,b⟩ ⟨(rfl : a = x), -⟩ he; exact hx ⟨b, he⟩)
  apply mem_of_superset (inter_mem (hu.mem_nhds (hxu rfl)) hb)
  rintro a ⟨hau, hba⟩ ⟨b, he⟩
  exact huv (a := (a,b)) ⟨hau, hKv (hba b he)⟩ he

theorem subseq [FirstCountableTopology Y] (h : HasCompactBounds R)
    (hc : IsClosed {p : X × Y | R p.1 p.2})
    {x : X} {u : ℕ → X} {v : ℕ → Y} (hx : Tendsto u atTop (𝓝 x))
    (hv : ∀ᶠ n in atTop, R (u n) (v n)) :
    ∃ y, R x y ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 y) := by
  obtain ⟨K, hcK, hb⟩ := h x
  have hK : ∀ᶠ n in atTop, v n ∈ K :=
    (hv.and (hx.eventually hb)).mono fun n hh => hh.2 _ hh.1
  obtain ⟨y, _, φ, hφ, hvφ⟩ := hcK.tendsto_subseq' hK.frequently
  refine ⟨y, ?_, φ, hφ, hvφ⟩
  exact hc.mem_of_tendsto ((hx.comp hφ.tendsto_atTop).prodMk_nhds hvφ)
    (hφ.tendsto_atTop.eventually hv)

end HasCompactBounds
end OAI.Topology
