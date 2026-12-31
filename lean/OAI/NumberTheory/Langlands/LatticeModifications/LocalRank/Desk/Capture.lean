module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Desk.Readout

/-!
# Capturing caps

If scalar target arrays dominate the source contribution,
we want one array nearly as good as the source in the reading.
By the sampling lemma of Test it's enough to have countably
many arrays such that in each scalar sheet every upper bound
for these arrays covers the source.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Desk

open Filter PressureRoots

lemma clip_approx {X : Type*} [Lattice X] [OrderBot X] [Ranked X] [Lowers X]
    (comp : ∀ t : ℝ, ∃ s, (letI := Ranked.metricSpace X; IsComplete s) ∧
      ∀ x : X, lower t x = ⊥ → x ∈ s)
    {x : X} {y : ℕ → X} {w t : ℝ}
    (hw : 0 < w) (ht : w ≤ t)
    (killed : ∀ n, lower t (y n) = ⊥)
    (mono : Monotone y)
    (le : ∀ z, (∀ n, y n ≤ z) → x ≤ z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, clip x ⊥ w ≤ clip (y n) ⊥ w + ε := by
  by_contra! no
  have bd : ∀ z ∈ Set.range y, rk z ≤ clip x ⊥ w / w * t + rk (⊥ : X) := by
    rintro _ ⟨n,rfl⟩
    have h := (clip_div_anti (y n) ⊥ hw ht).trans
      (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right he.le).trans (no n).le) hw.le)
    have c := (div_le_iff₀ (hw.trans_le ht)).mp h
    rw [clip_eq_gap, sup_bot_eq, killed, gap_eq, sup_bot_eq] at c
    exact sub_le_iff_le_add.mp c
  obtain ⟨s,hs,mem⟩ := comp t
  obtain ⟨z,hz,near⟩ := directed_rank_limit _ (Set.range_nonempty y)
    mono.directed_le.directedOn_range bd hs (by rintro _ ⟨n,rfl⟩; exact mem _ (killed n))
  have zx := le z (fun n => hz (Set.mem_range_self n))
  obtain ⟨_,⟨n,rfl⟩,small⟩ := near ε he
  have c := (clip_mono_left zx ⊥ w).trans (clip_triangle z (y n) ⊥ w)
  linarith [clip_le z (y n) w,no n]

private lemma sequence {X : Type*} [Preorder X] (ne : Nonempty X)
    (dir : Directed (· ≤ ·) (id : X → X)) {s : Set X} (hs : s.Countable) :
    ∃ a : ℕ → X, Monotone a ∧ ∀ x ∈ s, ∃ n, x ≤ a n := by
  choose cup left right using (show ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z from dir)
  obtain ⟨x⟩ := ne
  obtain ⟨f,h⟩ := (hs.insert x).exists_eq_range (Set.insert_nonempty _ _)
  let a : ℕ → X := Nat.rec x (fun i y => cup y (f i))
  refine ⟨a, monotone_nat_of_le_succ (fun _ => left ..), ?_⟩
  intro y hy
  obtain ⟨n,rfl⟩ := h.le (Set.mem_insert_of_mem x hy)
  exact ⟨n+1,right ..⟩

variable {I : Type} {U : UFrame I} {X : I → Type} {Ω : Type} [MeasurableSpace Ω]
    {C : (I → Ω) → Type*} [∀ e, Lattice (C e)] [∀ e, Ranked (C e)]
    [∀ e, Lowers (C e)] [∀ e, OrderBot (C e)]
    (g : Desk X U Ω C) {c d : Price X} {b : Ray X}

attribute [local instance] prob

lemma capture [U.CI]
    (comp : ∀ e (t : ℝ), ∃ s, (letI := Ranked.metricSpace (C e); IsComplete s) ∧
      ∀ x : C e, lower t x = ⊥ → x ∈ s)
    (hc : Cheap U c) (hd : Cheap U d)
    {s : Set g.arrays} (hs : s.Countable)
    (cover : ∀ a : g.arrays, ∀ e z, (∀ b ∈ s, g.take e d b ≤ z) → g.take e c a ≤ z)
    {w : ℝ} (hw : 0 < w) :
    g.capCost c w ≤ g.capCost d w := by
  obtain ⟨arr,m,h⟩ := sequence g.sound.ne.coe_sort g.directed hs
  have := g.ne_top
  refine le_of_tendsto (g.meter_change hc w) (.of_forall (fun a => ?_))
  refine (g.test_change hc hw.le a).via_countable g.read
    (fun n => g.test_change hd hw.le (arr n)) ?_ ?_ (fun n => g.meter_le hd hw.le (arr n))
  · apply Monotone.directed_le
    intro i j hij e
    exact clip_mono_left (g.take_mono hd hd (m hij) (.of_forall (fun _ _ => le_rfl)) e) ..
  intro e ε he
  have mono {b b' : g.arrays} (h : b ≤ b') :=
    g.take_mono hd hd h (.of_forall (fun _ _ => le_rfl)) e
  obtain ⟨t,ht⟩ := id hd
  refine clip_approx (y := fun n => g.take e d (arr n)) (comp e)
    hw (le_max_left w t) ?_ (fun _ _ h => mono (m h)) ?_ he
  · intro n
    rw [← g.take_sub hd _ (hw.le.trans (le_max_left w t))]
    apply (g.files (hd.sub _) _ _).free
    filter_upwards [ht] with x hx
    by_cases hy : x.2 ∈ (arr n).val x.1
    · simpa [rollTab,hy] using sub_nonpos.mpr (hx.trans (le_max_right w t))
    simp [rollTab,hy]
  intro z hz
  apply cover
  intro b hb
  obtain ⟨n,hn⟩ := h b hb
  exact (mono hn).trans (hz n)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Desk
