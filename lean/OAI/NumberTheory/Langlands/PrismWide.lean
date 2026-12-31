module

public import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Wide strips

If scores lie in [a,b], an alternative way to generate the specialization
is by fixed, sufficiently wide strips, ending at depths in [a,b].
This is useful e.g. for compatibility with tensor products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism.Sends

open Set

variable {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Lattice X] [Ranked X] [BT X] {o : X}
  {R : Prism L o} {F : Score L} {x : X} {a b w : ℝ}

omit [CutOK L] in
theorem strip_le_of_lower (hx : R.Sends F x)
    (hl : shift o a ≤ x) {u : L} (hu : u ≤ F.ge b) :
    R.strip a b u ≤ x :=
  (R.strip_mono _ _ hu).trans ((hx.strip_le _ _).trans (sup_le le_rfl hl))

theorem wide (hx : R.Sends F x)
    (hf : F.InRange a b) (hab : a ≤ b) (hw : b - a ≤ w) :
    IsLUB ((fun t => R.strip (t-w) t (F.ge t)) '' Icc a b) x := by
  have ht {t} (h : t ≤ b) : t - w ≤ a := by linarith
  have low := (hx.bounds hf).1
  constructor
  · rintro _ ⟨t,⟨-,h⟩,rfl⟩
    exact hx.strip_le_of_lower ((shift_mono le_rfl (ht h)).trans low) le_rfl
  · intro y hy
    have ha : shift o a ≤ y := by
      have e : F.ge a = ⊤ := top_unique (by simpa using hf.1 a)
      rw [← R.strip_top (ht hab), ← e]
      exact hy ⟨a, left_mem_Icc.mpr hab, rfl⟩
    refine le_sup_left.trans ((hx a).2 ?_)
    rintro _ ⟨t,rfl⟩
    change R.strip a t (F.ge t) ≤ y
    rcases le_total t a with h|h
    · rw [R.strip_le_case h]; exact ha
    rcases lt_or_ge b t with k|k
    · have e := hf.2 t
      rw [Score.ge_constant, ite_eq_right k.not_ge] at e
      rw [bot_unique e, R.strip_bot]
      exact ha
    rw [← R.sup_strip_left (ht k)]
    exact sup_le (hy ⟨t,⟨h,k⟩,rfl⟩) ha

end OAI.NumberTheory.Langlands.Prism.Sends

namespace OAI.NumberTheory.Langlands

open Set Filter Topology

variable {X Y : Type*} [Lattice X] [Ranked X] [RankCC X] [Lattice Y] [Ranked Y]

open scoped RankMetric in
theorem map_le_of_gap {s : Set X} (hs : s.Nonempty) {x : X} (hx : IsLUB s x)
    (f : X → Y) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (gapf : ∀ a b, gap (f a) (f b) = gap a b)
    {y : Y} (h : ∀ a ∈ s, f a ≤ y) : f x ≤ y := by
  let := Ranked.metricSpace X
  let := Ranked.metricSpace Y
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    change gap _ _ + gap _ _ = gap _ _ + gap _ _
    rw [gapf,gapf]
  let t : Set X := {a | a ≤ x ∧ f a ≤ y}
  have sub : s ⊆ t := fun a ha => ⟨hx.1 ha, h a ha⟩
  have : Nonempty t := (hs.mono sub).to_subtype
  have : IsDirectedOrder t :=
    ⟨fun a b => ⟨⟨a.val ⊔ b.val, sup_le a.2.1 b.2.1, by rw [sup]; exact sup_le a.2.2 b.2.2⟩,
      show _ ≤ _ ⊔ _ from le_sup_left, show _ ≤ _ ⊔ _ from le_sup_right⟩⟩
  have lim : Tendsto (fun a : t => a.val) atTop (𝓝 x) := by
    refine tendsto_atTop_isLUB (fun _ _ h => h) ?_
    rw [Subtype.range_val]
    exact ⟨fun _ ha => ha.1, fun _ h => hx.2 fun _ ha => h (sub ha)⟩
  exact le_of_tendsto ((hf.continuous.tendsto _).comp lim) (.of_forall fun a => a.2.2)

end OAI.NumberTheory.Langlands
