module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lexicographic minimization on compact sets

Given lower semicontinuous functions on a nonempty compact space,
indexed by a well-order, there is a point minimizing
all of them in turn (each minimization constrained by ties at all earlier coordinates).
-/

public section

namespace OAI.Optimization.Langlands

open Set

variable {ι α : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable [TopologicalSpace α] [T2Space α] {s : Set α}
variable {β : ι → Type*} [∀ i, LinearOrder (β i)]

/-- Lex minimization. Lower semicontinuity suffices on each tie fiber separately. -/
theorem exists_lex_min_cond (ks : IsCompact s) (hs : s.Nonempty)
    (f : ∀ i : ι, α → β i)
    (hf : ∀ (i : ι) (t : Set α), t ⊆ s → IsCompact t →
      (∀ x ∈ t, ∀ y ∈ t, ∀ j < i, f j x = f j y) →
      LowerSemicontinuousOn (f i) t) :
    ∃ x ∈ s, ∀ y ∈ s, ∀ i, (∀ j < i, f j x = f j y) → f i x ≤ f i y := by
  -- `W i` consists of points minimizing lexicographically through stage `i`.
  let W (i : ι) : Set α := {x ∈ s | ∀ j ≤ i, ∀ y ∈ s, (∀ k < j, f k x = f k y) → f j x ≤ f j y}
  have W_anti : Antitone W := fun i j le _ h => ⟨h.1, fun k ki => h.2 k (ki.trans le)⟩
  have tie (i) : ∀ x ∈ W i, ∀ y ∈ W i, f i x = f i y := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx y hy
      have H (j) (h : j < i) := ih j h x (W_anti h.le hx) y (W_anti h.le hy)
      exact le_antisymm (hx.2 i le_rfl y hy.1 H) (hy.2 i le_rfl x hx.1 fun j h => (H j h).symm)
  -- Intersection through a limit stage (empty set of previous stages allowed).
  let T (I : Set ι) := s ∩ ⋂ j : I, W j
  have lim (I : Set ι) (H : ∀ j ∈ I, IsCompact (W j) ∧ (W j).Nonempty) :
      IsCompact (T I) ∧ (T I).Nonempty := by
    have cl (j : I) := (H j j.property).1.isClosed
    refine ⟨ks.inter_right (isClosed_iInter cl), ?_⟩
    apply ks.inter_iInter_nonempty _ cl
    intro u
    rcases u.eq_empty_or_nonempty with hu | hu
    · simpa [hu] using hs
    let m := u.max' hu
    obtain ⟨x, hx⟩ := (H m m.property).2
    exact ⟨x, hx.1, mem_iInter₂.mpr fun j hj => W_anti (show j ≤ m from u.le_max' _ hj) hx⟩
  have stage (i : ι) : IsCompact (W i) ∧ (W i).Nonempty := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let t := T (Iio i)
      have prev {x} (hx : x ∈ t) (j : ι) (h : j < i) : x ∈ W j :=
        mem_iInter.mp hx.2 ⟨j, h⟩
      have tie' (x) (hx : x ∈ t) (y) (hy : y ∈ t) (j) (h : j < i) :=
        tie j x (prev hx j h) y (prev hy j h)
      obtain ⟨k, ne⟩ := lim (Iio i) ih
      have cont := hf i t inter_subset_left k tie'
      obtain ⟨a, ha, low⟩ := cont.exists_isMinOn ne k
      have split : W i = t ∩ f i ⁻¹' Iic (f i a) := by
        ext x
        constructor
        · intro hx
          have hx' : x ∈ t := ⟨hx.1, mem_iInter.mpr fun j => W_anti (le_of_lt j.property) hx⟩
          exact ⟨hx', hx.2 i le_rfl a ha.1 (tie' x hx' a ha)⟩
        · rintro ⟨hx, hx' : f i x ≤ f i a⟩
          refine ⟨hx.1, ?_⟩
          intro j hj
          rcases lt_or_eq_of_le hj with lt | rfl
          · exact (prev hx j lt).2 j le_rfl
          intro y hy tie_y
          have hy' : y ∈ t := by
            refine ⟨hy, mem_iInter.mpr fun k => ⟨hy, ?_⟩⟩
            intro k' hk' z hz hz'
            have lt := lt_of_le_of_lt hk' k.property
            rw [← tie_y k' lt]
            apply (prev hx k k.property).2 k' hk' z hz
            exact fun m hm => (tie_y m (hm.trans lt)).trans (hz' m hm)
          exact hx'.trans (low hy')
      rw [split]
      exact ⟨cont.isCompact_inter_preimage_Iic k _, a, ha, le_rfl⟩
  obtain ⟨x, hx⟩ := (lim univ fun i _ => stage i).2
  exact ⟨x, hx.1, fun y hy i => (mem_iInter.mp hx.2 ⟨i, trivial⟩).2 i le_rfl y hy⟩

theorem exists_lex_min (ks : IsCompact s) (hs : s.Nonempty)
    (f : ∀ i : ι, α → β i)
    (hf : ∀ i, LowerSemicontinuousOn (f i) s) :
    ∃ x ∈ s, ∀ y ∈ s, ∀ i, (∀ j < i, f j x = f j y) → f i x ≤ f i y :=
  exists_lex_min_cond ks hs f fun i _ h _ _ => (hf i).mono h

theorem exists_lex_max (ks : IsCompact s) (hs : s.Nonempty)
    (f : ∀ i : ι, α → β i)
    (hf : ∀ i, UpperSemicontinuousOn (f i) s) :
    ∃ x ∈ s, ∀ y ∈ s, ∀ i, (∀ j < i, f j x = f j y) → f i y ≤ f i x :=
  exists_lex_min (β := fun i => (β i)ᵒᵈ) ks hs f hf

end OAI.Optimization.Langlands
