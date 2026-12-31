module

public import OAI.NumberTheory.Langlands.PressureBook

/-!
# Approximating a constant-price envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OrderSheet


variable {I : Type*} {U : UFrame I} {S : I → Type*}
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {B : OrderSheet U S A}
  {s : Set (Σ i, S i)} {a : A} {h : ℝ}

lemma reach [RankCC A] (r : B.surface.Forms a (U.sees s) (fun _ => h))
    {ε : ℝ} (he : 0 < ε) :
    ∃ t ⊆ s, B.writes t ∧ gap a (B.take (t.indicator fun _ => h)) < ε := by
  let T (t : Set (Σ i, S i)) := B.take (t.indicator fun _ => h)
  let D := {x | ∃ t ⊆ s, B.writes t ∧ T t = x}
  have mono {t u : Set (Σ i, S i)} (wt : B.writes t) (wu : B.writes u) (le : t ⊆ u) :
      T t ≤ T u := by
    apply (B.files_tab wt _).take_mono (B.files_tab wu _)
    apply Filter.Eventually.of_forall
    intro z hz
    by_cases ht : z ∈ t
    · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (le ht), le_refl]
    · simp [ht] at hz
  have ne : D.Nonempty := ⟨_, ∅, Set.empty_subset _, B.writes_empty, rfl⟩
  have dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨t, st, wt, rfl⟩ _ ⟨u, su, wu, rfl⟩
    have w := B.writes_union wt wu
    exact ⟨_, ⟨_, Set.union_subset st su, w, rfl⟩,
      mono wt w Set.subset_union_left, mono wu w Set.subset_union_right⟩
  have sub : D ⊆ Set.Icc ⊥ a := by
    rintro _ ⟨t, st, wt, rfl⟩
    exact ⟨bot_le, covers_sees.mp r.covers wt st⟩
  obtain ⟨l, up, ap⟩ := directed_rank_limit D ne dir
    (fun _ hx => rk_mono (sub hx).2) (RankCC.complete _ _) sub
  have le : a ≤ l :=
    r.le (covers_sees.mpr fun _ wt st => up ⟨_, st, wt, rfl⟩)
  obtain ⟨_, ⟨_, st, wt, rfl⟩, g⟩ := ap ε he
  exact ⟨_, st, wt, lt_of_le_of_lt (gap_mono_left le _) g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OrderSheet
