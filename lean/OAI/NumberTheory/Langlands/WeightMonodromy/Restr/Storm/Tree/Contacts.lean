module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore
public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-!
# Contact splitting and the recursion for depth requirements and loss bounds

At a split we use the minimum contact among distinct labels and separate
one equivalence class for strictly higher contact. To descend to a child at
an available translation t (see `Deep`), we can pay out the sibling's
contribution, thereby increasing the available translation.
-/

namespace Tree

open Real

variable {G : Type} {P : PhaseData G} {U V W : Stack G} {c w h t : ℝ}

theorem leaf_or_split (vp : P.Valid) (hu : P.Ultrametric) (ne : U.labels.Nonempty) :
    (∃ a, U.labels = {a}) ∨
    ∃ c V W, U.Split P c V W ∧
      (0 ≤ c ∧ ∀ a ∈ U.labels, ∀ b ∈ U.labels, a ≠ b → c ≤ P.contact a b) := by
  classical
  by_cases lone : U.labels.card = 1
  · exact .inl (Finset.card_eq_one.mp lone)
  right
  have lt : 1 < U.labels.card :=
    lt_of_le_of_ne (Finset.card_pos.mpr ne) (Ne.symm lone)
  obtain ⟨⟨a,b⟩, hs, hmin⟩ := Finset.exists_min_image U.labels.offDiag
    (fun p => P.contact p.1 p.2) (by
      rw [← Finset.card_pos, Finset.offDiag_card, Nat.sub_pos_iff_lt]
      exact lt_mul_of_one_lt_right (Finset.card_pos.mpr ne) lt)
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hs
  let c := P.contact a b
  have small g (hg : g ∈ U.labels) j (hj : j ∈ U.labels) (ne : g ≠ j) :
      c ≤ P.contact g j := hmin (g,j) (Finset.mem_offDiag.mpr ⟨hg,hj,ne⟩)
  let F g := a = g ∨ c < P.contact a g
  refine ⟨c, { U with labels := U.labels.filter F },
    { U with labels := U.labels.filter (¬ F ·) }, ?_,
    vp.contact_nonneg a b, small⟩
  refine ⟨⟨rfl, rfl, Finset.filter_subset ..⟩, ⟨rfl, rfl, Finset.filter_subset ..⟩,
    ?_, ?_, ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩⟩,
    ⟨b, Finset.mem_filter.mpr ⟨hb, not_or.mpr ⟨hab, lt_irrefl _⟩⟩⟩, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ x y =>
      (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp x).2
  · intro g hg
    by_cases fg : F g
    · exact .inl (Finset.mem_filter.mpr ⟨hg, fg⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hg, fg⟩)
  · intro g x j y
    obtain ⟨hg, fg⟩ := Finset.mem_filter.mp x
    obtain ⟨hj, fj⟩ := Finset.mem_filter.mp y
    have diff : g ≠ j := by rintro rfl; exact fj fg
    refine le_antisymm ?_ (small g hg j hj diff)
    obtain ⟨haj, low⟩ := not_or.mp fj
    by_contra! high
    apply low
    rcases fg with rfl | near
    · exact high
    · exact (lt_min near high).trans_le (hu haj)

def d (P : PhaseData G) (U : Stack G) (a : G) : ℝ :=
  ∑ j ∈ U.labels, P.contact a j

def Deep (P : PhaseData G) (U : Stack G) (w h t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ a ∈ U.labels, ∀ j ∈ U.labels,
    t + w * exp U.r * (d P U a + P.contact a j) ≤ h

def bill (P : PhaseData G) (U : Stack G) (w : ℝ) : ℝ :=
  w ^ 2 * (exp U.r - exp U.l) * ((∑ a ∈ U.labels, d P U a) / 2)

variable (s : U.Split P c V W)
include s

theorem swap (vp : P.Valid) : U.Split P c W V :=
  ⟨s.right, s.left, s.disjoint.symm, fun _ h => (s.cover h).symm,
    s.right_nonempty, s.left_nonempty,
    fun _ ha _ hb => (vp.contact_symm ..).trans (s.contact hb ha)⟩

theorem cross : ∃ a ∈ U.labels, ∃ b ∈ U.labels, a ≠ b ∧ P.contact a b = c := by
  obtain ⟨a, ha⟩ := s.left_nonempty
  obtain ⟨b, hb⟩ := s.right_nonempty
  refine ⟨a, s.left.labels ha, b, s.right.labels hb, ?_, s.contact ha hb⟩
  rintro rfl
  exact Finset.disjoint_left.mp s.disjoint ha hb

theorem smaller : V.labels.card < U.labels.card := by
  suffices V.card < U.card by
    unfold Stack.card at this
    exact_mod_cast this
  rw [s.card, lt_add_iff_pos_right, Stack.card]
  exact_mod_cast Finset.card_pos.mpr s.right_nonempty

theorem split_d {a} (ha : a ∈ V.labels) :
    d P U a = d P V a + W.card * c := by
  classical
  rw [d, Stack.labels_union s, Finset.sum_union s.disjoint, d,
    Stack.card, ← nsmul_eq_mul, ← Finset.sum_const]
  exact congrArg _ (Finset.sum_congr rfl fun _ hb => s.contact ha hb)

theorem split_d_block :
    ∑ a ∈ V.labels, d P U a =
      ∑ a ∈ V.labels, d P V a + V.card * (W.card * c) := by
  nth_rw 1 [Stack.card]
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ => split_d s

theorem split_bill (vp : P.Valid) :
    bill P U w = bill P V w + bill P W w +
      V.total w * W.total w * c * (exp U.r - exp U.l) := by
  classical
  unfold bill Stack.total
  rw [Stack.labels_union s, Finset.sum_union s.disjoint, split_d_block s, split_d_block (swap s vp),
    s.left.l, s.left.r, s.right.l, s.right.r]
  ring

theorem deep_left (hw : 0 ≤ w) (hc : 0 ≤ c) (dp : Deep P U w h t) :
    Deep P V w h ((U.total w - V.total w) * c * exp U.r + t) := by
  rw [s.total, add_sub_cancel_left]
  refine ⟨add_nonneg (mul_nonneg (mul_nonneg (W.total_nonneg hw) hc) (exp_pos _).le) dp.1, ?_⟩
  intro a ha j hj
  rw [s.left.r, Stack.total]
  refine le_trans (le_of_eq ?_) (dp.2 a (s.left.labels ha) j (s.left.labels hj))
  rw [split_d s ha]
  ring

/-- The full ramp fits: `d` plus one cross-contact covers the
minimum contact times the cardinality. -/
theorem room (vp : P.Valid) (hw : 0 ≤ w)
    (hb : ∀ a ∈ U.labels, ∀ j ∈ U.labels, a ≠ j → c ≤ P.contact a j)
    (dp : Deep P U w h t) :
    t + U.total w * c * exp U.r ≤ h := by
  classical
  obtain ⟨a, ha, b, hb', _, e⟩ := cross s
  have q : U.card * c ≤ d P U a + P.contact a b := calc
    _ = ∑ _ ∈ U.labels, c := by simp [Stack.card]
    _ ≤ ∑ j ∈ U.labels, (P.contact a j + if a = j then c else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases eq : a = j
      · subst j; simp [vp.contact_self]
      · simpa [eq] using hb a ha j hj eq
    _ = _ := by simp [Finset.sum_add_distrib, d, e, ha]
  apply le_trans _ (dp.2 a ha b hb')
  rw [show U.total w * c * exp U.r = w * exp U.r * (U.card * c) by unfold Stack.total; ring]
  gcongr

end Tree
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
