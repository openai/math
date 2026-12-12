module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Body

/-!
# Closing directed unions

Used for ambient and pad.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateHull

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter

variable {X : Type*} [MetricSpace X]
variable {ι : Type*} [Nonempty ι] {s : ι → Set X}

lemma compact_approx (hd : Directed (· ⊆ ·) s)
    {K : Set X} (hK : IsCompact K) (hk : K ⊆ closure (⋃ i, s i)) {ε : ℝ} (he : 0 < ε) :
    ∃ i, ∀ x ∈ K, ∃ y ∈ s i, dist x y ≤ ε := by
  obtain ⟨i,h⟩ := hK.elim_directed_cover
    (fun i => Metric.thickening ε (s i)) (fun _ => Metric.isOpen_thickening)
    (fun x hx => by
      obtain ⟨y,hy,g⟩ := Metric.mem_closure_iff.mp (hk hx) _ he
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨i, Metric.mem_thickening_iff.mpr ⟨y,hi,g⟩⟩)
    (fun i j => (hd i j).imp fun _ => And.imp
      (Metric.thickening_subset_of_subset _) (Metric.thickening_subset_of_subset _))
  exact ⟨i, fun x hx => (Metric.mem_thickening_iff.mp (h hx)).imp fun _ =>
    And.imp_right le_of_lt⟩

variable [Space X] [WSpace X] [CompleteSpace X]

lemma closeUnion (hd : Directed (· ⊆ ·) s)
    (hb : ∀ i, (s i).Nonempty → StateHull (s i)) (hne : (⋃ i, s i).Nonempty) :
    StateHull (closure (⋃ i, s i)) where
  closed := isClosed_closure
  nonempty := hne.mono subset_closure
  geoconvex := by
    apply Geoconvex.closure
    intro x hx y hy t
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k,h,g⟩ := hd i j
    exact Set.mem_iUnion.mpr ⟨k, (hb k ⟨x,h hx⟩).geoconvex (h hx) (g hy) t⟩
  wClosed u hu := by
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨i,h⟩ := compact_approx hd (isCompact_range u.continuous)
      (Set.range_subset_iff.mpr hu) (half_pos he)
    obtain ⟨x,hx,_⟩ := h _ ⟨1,rfl⟩
    obtain ⟨y,hy,d⟩ := ((hb i ⟨x,hx⟩).tube (half_pos he).le).wClosed u fun z => h _ ⟨z,rfl⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨i,hy⟩, d.trans_lt (half_lt_self he)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.StateHull
