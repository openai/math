module

public import Mathlib.Topology.LocallyFinite

/-!
# Gluing maps on disjoint open sets

For each set in a disjoint, locally finite family of open sets, take a continuous
map that fixes the complement pointwise. Use the given map on its open set and
the identity elsewhere. The resulting map is continuous even at boundary points.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Topology

structure ZoneMaps (ι X : Type*) [TopologicalSpace X] where
  zone : ι → Set X
  move : ι → X → X
  open_zone (i) : IsOpen (zone i)
  unique ⦃i j x⦄ : x ∈ zone i → x ∈ zone j → i = j
  locallyFinite : LocallyFinite zone
  outside ⦃i x⦄ : x ∉ zone i → move i x = x
  continuous_move (i) : Continuous (move i)

namespace ZoneMaps
variable {ι X : Type*} [TopologicalSpace X]
variable (M : ZoneMaps ι X) {i : ι} {x : X}

def glue (x : X) : X := by
  classical exact if h : ∃ i, x ∈ M.zone i then M.move h.choose x else x

lemma off (h : ∀ i, x ∉ M.zone i) : M.glue x = x :=
  dite_eq_right (not_exists.mpr h)

lemma onZone (h : x ∈ M.zone i) : M.glue x = M.move i x := by
  have hex : ∃ i, x ∈ M.zone i := ⟨i,h⟩
  rw [glue, dite_eq_left hex, M.unique hex.choose_spec h]

lemma onClosure (h : x ∈ closure (M.zone i)) : M.glue x = M.move i x := by
  by_cases hex : ∃ j, x ∈ M.zone j
  · obtain ⟨j, hj⟩ := hex
    obtain ⟨y,hy,hyi⟩ := mem_closure_iff.mp h _ (M.open_zone j) hj
    exact M.unique hy hyi ▸ M.onZone hj
  · have := not_exists.mp hex
    rw [M.off this, M.outside (this i)]

lemma continuous : Continuous M.glue := by
  have h1 : ContinuousOn M.glue (⋃ i, closure (M.zone i)) :=
    M.locallyFinite.closure.continuousOn_iUnion (fun _ => isClosed_closure) fun i =>
      (M.continuous_move i).continuousOn.congr (fun _ hx => M.onClosure hx)
  have h2 : ContinuousOn M.glue (⋃ i, M.zone i)ᶜ :=
    continuousOn_id.congr fun _ hx => M.off fun i hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
  refine continuousOn_univ.mp ((h1.union_of_isClosed h2
    (M.locallyFinite.closure.isClosed_iUnion (fun _ => isClosed_closure))
    (isOpen_iUnion M.open_zone).isClosed_compl).mono ?_)
  intro x _
  by_cases hx : x ∈ ⋃ i, M.zone i
  · exact Or.inl (iUnion_mono (fun _ => subset_closure) hx)
  · exact Or.inr hx

lemma off_eventually (h : ∀ i, x ∉ closure (M.zone i)) :
    ∀ᶠ y in 𝓝 x, M.glue y = y := by
  filter_upwards [M.locallyFinite.closure.eventually_subset (fun _ => isClosed_closure) x]
    with y hy
  exact M.off fun i hi => h i (@hy i (subset_closure hi))

lemma mem_iff (h : ∀ i, MapsTo (M.move i) (M.zone i) (M.zone i)) :
    M.glue x ∈ M.zone i ↔ x ∈ M.zone i := by
  constructor
  · by_cases hex : ∃ j, x ∈ M.zone j
    · obtain ⟨j,hj⟩ := hex
      rw [M.onZone hj]
      exact fun hi => M.unique (h j hj) hi ▸ hj
    · rw [M.off (not_exists.mp hex)]
      exact id
  · intro hx
    rw [M.onZone hx]
    exact h i hx

lemma off_back (h : ∀ i, MapsTo (M.move i) (M.zone i) (M.zone i))
    (hx : ∀ i, M.glue x ∉ M.zone i) : M.glue x = x :=
  M.off fun i hi => hx i ((M.mem_iff h).mpr hi)

end ZoneMaps
end OAI.Topology
