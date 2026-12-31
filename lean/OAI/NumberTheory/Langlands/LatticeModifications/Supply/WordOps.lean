module

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
# Face, word, marker and score operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {F G : Face}

namespace Face

theorem slots_mono (s : F ⊆ G) : F.slots ⊆ G.slots :=
  Finset.image_subset_image s

theorem slots_nonempty (s : F.Nonempty) : F.slots.Nonempty := s.image _

theorem mem_onSlots {c} {S} : c ∈ F.onSlots S ↔ c ∈ F ∧ c.1 ∈ S :=
  Finset.mem_filter

theorem onSlots_subset (F : Face) (S) : F.onSlots S ⊆ F :=
  Finset.filter_subset _ _

theorem slots_onSlots (F : Face) (S) : (F.onSlots S).slots = F.slots ∩ S := by
  ext
  simp [mem_slots, mem_onSlots]

theorem name_mem {s} (h : s ∈ F.slots) : (s, F.name s) ∈ F := by
  classical
  have hn := mem_slots.mp h
  unfold name
  rw [dite_eq_left hn]
  exact Nat.find_spec hn

theorem supports.mono {X : Type*} [Zero X] {x : Col → X} (a : F.supports x) (s : F ⊆ G) :
    G.supports x := fun c h => a c (fun p => h (s p))

theorem supports_zero {X : Type*} [Zero X] (F : Face) : F.supports (0 : Col → X) :=
  fun _ _ => rfl

variable {X : Type*} {x y : Col → X}

theorem supports.add [AddZeroClass X] (a : F.supports x) (b : F.supports y) : F.supports (x+y) :=
  fun c h => by simp [a c h, b c h]

theorem supports.neg [NegZeroClass X] (a : F.supports x) : F.supports (-x) :=
  fun c h => by simp [a c h]

theorem supports.sub [AddGroup X] (a : F.supports x) (b : F.supports y) : F.supports (x-y) :=
  fun c h => by simp [a c h, b c h]

theorem supports.sup [Zero X] [SemilatticeSup X] (a : F.supports x) (b : F.supports y) :
    F.supports (x ⊔ y) := fun c h => by
  change x c ⊔ y c = _
  simp [a c h, b c h]

end Face

variable {A B C : Tokens}

namespace Tokens

theorem fits_empty (F : Face) : Fits ∅ F := by simp [Fits]

theorem Fits.mono (a : A.Fits F) (s : B ⊆ A) : B.Fits F :=
  ⟨fun _ h => a.1 _ (s h), fun _ h => a.2 _ (s h)⟩

theorem Fits.enlarge (a : A.Fits F) (s : F ⊆ G) : A.Fits G :=
  ⟨fun _ h => Face.slots_mono s (a.1 _ h), fun _ h _ _ e => s (a.2 _ h _ _ e)⟩

theorem Fits.union (a : A.Fits F) (b : B.Fits F) : Fits (A ∪ B) F :=
  ⟨Finset.forall_mem_union.mpr ⟨a.1,b.1⟩, Finset.forall_mem_union.mpr ⟨a.2,b.2⟩⟩

theorem regular_empty : Regular ∅ := by simp [Regular]

theorem Regular.mono (a : A.Regular) (s : B ⊆ A) : B.Regular :=
  fun _ h => a _ (s h)

theorem Regular.union (a : A.Regular) (b : B.Regular) : Regular (A ∪ B) :=
  Finset.forall_mem_union.mpr ⟨a,b⟩

/-- No markers. -/
def Unmarked (A : Tokens) : Prop :=
  ∀ t ∈ A, ∀ k d, t.kind ≠ .mark k d

theorem Unmarked.regular (a : A.Unmarked) : A.Regular :=
  fun _ h _ => a _ h _ _

theorem Steps.unmarked (a : A.Steps) : A.Unmarked := by
  intro t h
  obtain ⟨_,e⟩ := a t h
  simp [e]

theorem Steps.regular (a : A.Steps) : A.Regular := a.unmarked.regular

theorem width_empty : width ∅ = 0 := by ext; simp [width]

theorem width_singleton (t : Token) : width {t} = t.width := by ext; simp [width]

theorem width_union (s : Disjoint A B) : width (A ∪ B) = A.width+B.width := by
  ext; exact Finset.sum_union s

theorem width_sdiff (s : A ⊆ B) : width (B \ A) = B.width-A.width := by
  exact eq_sub_of_add_eq (by rw [← width_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset s])

theorem mem_onSlots {t} {S} : t ∈ A.onSlots S ↔ t ∈ A ∧ t.slot ∈ S :=
  Finset.mem_filter

theorem width_onSlots (A : Tokens) (S) (c) :
    (A.onSlots S).width c = if c.1 ∈ S then A.width c else 0 := by
  split
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t tA h
    rw [Token.width, ite_eq_right]
    intro e
    apply h
    exact mem_onSlots.mpr ⟨tA,e ▸ ‹_›⟩
  · refine Finset.sum_eq_zero fun t tA => ?_
    rw [Token.width, ite_eq_right]
    intro e
    exact ‹c.1 ∉ S› (e.symm ▸ (mem_onSlots.mp tA).2)

end Tokens

namespace Marker

variable {m : Marker}

theorem mem_word {t} : t ∈ m.word ↔ ∃ s ∈ m.slots, m.token s = t :=
  Finset.mem_image

theorem token_mem {s} (h : s ∈ m.slots) : m.token s ∈ m.word :=
  mem_word.mpr ⟨_,h,rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem width (m : Marker) : m.word.width = 0 := by
  ext
  refine Finset.sum_eq_zero fun t h => ?_
  obtain ⟨_,_,rfl⟩ := mem_word.mp h
  simp [Token.width, token]

theorem addr_of_mem {t} (h : t ∈ m.word) : t.addr = m.addr := by
  obtain ⟨_,_,rfl⟩ := mem_word.mp h
  rfl

theorem regular (h : m.low = false) : m.word.Regular := by
  intro t ht
  obtain ⟨_,_,rfl⟩ := mem_word.mp ht
  simp [token,h]

theorem For.regular (a : m.For F) : m.word.Regular := Marker.regular a.2.1

theorem For.nonempty (a : m.For F) (h : F.Nonempty) : m.word.Nonempty :=
  (a.1.symm ▸ F.slots_nonempty h : m.slots.Nonempty).image _

/-- Common kit score on marks. -/
def score (m : Marker) (K : Kit) : ℚ ×ₗ ℕ :=
  toLex (K.key m.addr, if m.low then 1 else 2)

theorem score_of_mem (K : Kit) {t} (h : t ∈ m.word) : K.score t = m.score K := by
  obtain ⟨_,_,rfl⟩ := mem_word.mp h
  unfold Kit.score token score
  cases m.low <;> rfl

theorem word_onSlots (m : Marker) (S) : (m.onSlots S).word = m.word.onSlots S := by
  ext t
  rw [mem_word, Tokens.mem_onSlots, mem_word]
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨h,i⟩ := Finset.mem_inter.mp h
    exact ⟨⟨_,h,rfl⟩,i⟩
  · rintro ⟨⟨s,h,rfl⟩,i⟩
    exact ⟨_,Finset.mem_inter.mpr ⟨h,i⟩,rfl⟩

theorem disjoint_unmarked (a : A.Unmarked) (m : Marker) : Disjoint A m.word :=
  Finset.disjoint_left.mpr fun t h i => by
    obtain ⟨_,_,rfl⟩ := mem_word.mp i
    exact a _ h _ _ rfl

end Marker

namespace Kit

variable {K L : Kit} {m : Marker}

theorem before_empty (K : Kit) (A : Tokens) : K.Before A ∅ := by simp [Before]
theorem empty_before (K : Kit) (A : Tokens) : K.Before ∅ A := by simp [Before]

theorem Before.mono {D : Tokens} (h : K.Before A B) (l : C ⊆ A) (r : D ⊆ B) : K.Before C D :=
  fun _ a _ b => h _ (l a) _ (r b)

theorem Before.union_left (h : K.Before A C) (i : K.Before B C) : K.Before (A ∪ B) C :=
  Finset.forall_mem_union.mpr ⟨h,i⟩

theorem Before.union_right (h : K.Before A B) (i : K.Before A C) : K.Before A (B ∪ C) :=
  fun t a => Finset.forall_mem_union.mpr ⟨h t a,i t a⟩

theorem Before.trans (h : K.Before A B) (i : K.Before B C) (b : B.Nonempty) : K.Before A C := by
  obtain ⟨t,a⟩ := b
  exact fun x p y q => lt_trans (h x p t a) (i t a y q)

theorem Before.disjoint (h : K.Before A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ a b => lt_irrefl _ (h _ a _ b)

theorem marked_word (K : Kit) (m : Marker) : K.Marked m.word m :=
  ⟨Finset.Subset.refl _, by simp [Before]⟩

theorem Marked.mono (h : K.Marked A m) (b : B ⊆ A) (s : m.word ⊆ B) : K.Marked B m :=
  ⟨s,h.before.mono (Finset.sdiff_subset_sdiff b (Finset.Subset.refl _)) (Finset.Subset.refl _)⟩

theorem Marked.union (h : K.Marked A m) (b : K.Before B m.word) : K.Marked (A ∪ B) m := by
  refine ⟨h.subset.trans Finset.subset_union_left, (h.before.union_left b).mono ?_ (Finset.Subset.refl _)⟩
  intro t
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem Before.marked (h : K.Before A m.word) : K.Marked (A ∪ m.word) m := by
  rw [Finset.union_comm]
  exact (K.marked_word m).union h

theorem score_eq (k : K ≤ L) {t} (a : t ∈ K.tokens) : K.score t = L.score t := by
  unfold score
  rw [k.2 _ a]

theorem before_iff (k : K ≤ L) (a : A ⊆ K.tokens) (b : B ⊆ K.tokens) :
    K.Before A B ↔ L.Before A B :=
  ⟨fun h _ t _ s => by rw [← score_eq k (a t), ← score_eq k (b s)]; exact h _ t _ s,
   fun h _ t _ s => by rw [score_eq k (a t), score_eq k (b s)]; exact h _ t _ s⟩

theorem marked_iff (k : K ≤ L) (a : A ⊆ K.tokens) :
    K.Marked A m ↔ L.Marked A m :=
  ⟨fun h => ⟨h.subset,(before_iff k (Finset.sdiff_subset.trans a) (h.subset.trans a)).mp h.before⟩,
   fun h => ⟨h.subset,(before_iff k (Finset.sdiff_subset.trans a) (h.subset.trans a)).mpr h.before⟩⟩

theorem before_word (h : ∀ t ∈ A, K.score t < m.score K) : K.Before A m.word :=
  fun _ a _ b => Marker.score_of_mem _ b ▸ h _ a

end Kit

theorem Scale.unit_pos (s : Scale) (m : Marker) : 0 < s.unit m :=
  Finset.prod_pos (fun _ _ => s.pos _)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
