module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Rotating a fold
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type}

lemma Fold.rel_or_rel (f : Fold Leg) {R : Leg → Leg → Prop}
    (h : f.order.Pairwise R) {i j} (hne : i ≠ j) : R i j ∨ R j i := by
  have h' : f.order.Pairwise fun i j ↦ R i j ∨ R j i := h.imp (fun hij ↦ Or.inl hij)
  have : Std.Symm (fun i j ↦ R i j ∨ R j i) := ⟨fun _ _ ↦ Or.symm⟩
  exact h'.forall (f.mem i) (f.mem j) hne

namespace ClockData

variable (c : ClockData Leg) {p : ℕ} {t : c.Color}

/-- Two legs in order within a period. -/
def Arc (P : ℝ) (t : c.Color) (i i' : Leg) : Prop :=
  ∀ j j', c.time t (.inl i') j' - c.time t (.inl i) j ∈ Set.Ioo 0 P

lemma chamber_iff_arc (p : ℕ) (f : Fold Leg) (t : c.Color) :
    c.Chamber p f t ↔
      c.Basic t ∧
      (∀ i j k, c.time t (.inl i) j - c.time t (.inl i) k < Real.log p) ∧
      f.order.Pairwise (c.Arc (Real.log p) (c.fold p f t)) := by
  constructor
  · intro h
    refine ⟨h.basic, ?_, ?_⟩
    · intro i j k
      simpa only [time_fold, sub_sub_sub_cancel_right] using h.spread i j i k
    · apply h.strict.pairwise.imp
      exact fun {i i'} hb j j' ↦ ⟨sub_pos.mpr (hb j j'), h.spread _ _ _ _⟩
  · rintro ⟨hb, hs, hp⟩
    refine ⟨⟨basic_fold_iff.2 hb, ?_⟩, ?_⟩
    · apply hp.imp
      exact fun h _ _ ↦ sub_pos.mp (h _ _).1
    · intro i j i' j'
      by_cases he : i = i'
      · subst i'
        rw [time_fold, time_fold, sub_sub_sub_cancel_right]
        exact hs _ _ _
      rcases f.rel_or_rel hp he with h | h
      · obtain ⟨lo, hi⟩ := h j j'
        linarith
      · exact (h j' j).2

variable {c}

lemma chamber_rotate {f g : Fold Leg} (hr : f.Rotate g) :
    c.Chamber p f t ↔ c.Chamber p g t := by
  obtain ⟨l, i, hf, hg, hi, hne⟩ := hr
  have ni : i ∉ l := (List.nodup_cons.mp (hg ▸ g.nodup)).1
  have same (x) (hx : x ∈ l) (j) :
      c.time (c.fold p f t) (.inl x) j = c.time (c.fold p g t) (.inl x) j := by
    rw [time_fold, time_fold, extend_inl, extend_inl]
    simp only [Fold.lag, hne x (fun e ↦ ni (e ▸ hx))]
  have first (j) :
      c.time (c.fold p f t) (.inl i) j = c.time (c.fold p g t) (.inl i) j + Real.log p := by
    rw [time_fold, time_fold, extend_inl, extend_inl]
    simp only [Fold.lag, hi, Int.cast_add, Int.cast_one]
    ring
  rw [chamber_iff_arc, chamber_iff_arc, hf, hg]
  simp only [List.pairwise_append, List.pairwise_singleton, true_and,
    List.mem_singleton, forall_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [List.pairwise_cons, and_comm]
  refine and_congr (forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_) ?_
  · unfold Arc
    rw [forall_comm]
    exact forall_congr' fun j ↦ forall_congr' fun k ↦ by
      rw [first, same x hx]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · constructor <;> apply List.Pairwise.imp_of_mem <;>
      intro x y hx hy <;> simp only [Arc, same x hx, same y hy, imp_self]

end ClockData

end OAI.NumberTheory.Langlands.LatticeModifications
