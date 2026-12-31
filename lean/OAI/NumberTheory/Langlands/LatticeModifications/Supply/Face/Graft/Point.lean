module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White

/-!
# Splitting a face into slot-disjoint parts

Pointwise manipulation of widths and inventory/markers under a
two-way slot split `F.Graft G H`. In particular we can ask for
**synchronized** markers with `mx.word ∪ my.word = m.word`.
Marker speed comparisons then needed on each side separately:
if words are marked on each side, their union is jointly marked.

Names in namespace `Supply.Face.Graft` favor left-side lemmas;
right-side facts follow by symmetry.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Supply.Face

structure Graft (F G H : Face) : Prop where
  slots : Disjoint F.slots G.slots
  union : F ∪ G = H

namespace Graft

variable {F G H : Face} (h : F.Graft G H)
include h

theorem symm : G.Graft F H := ⟨h.slots.symm, (Finset.union_comm _ _).trans h.union⟩

theorem sub : F ⊆ H := h.union ▸ Finset.subset_union_left

theorem subslots : F.slots ⊆ H.slots := slots_mono h.sub

theorem slots_union : F.slots ∪ G.slots = H.slots :=
  (Finset.image_union _ _).symm.trans (congrArg Face.slots h.union)

omit h in
private theorem slot_of {F : Face} {c : Col} (hc : c ∈ F) : c.1 ∈ F.slots :=
  Finset.mem_image_of_mem _ hc

theorem not_right {c : Col} (hs : c.1 ∈ F.slots) : c ∉ G :=
  fun hc => Finset.disjoint_left.mp h.slots hs (slot_of hc)

theorem disjoint : Disjoint F G :=
  Finset.disjoint_left.mpr fun _ hc => h.not_right (slot_of hc)

theorem mem_left {c : Col} (hc : c ∈ H) (hs : c.1 ∈ F.slots) : c ∈ F :=
  ((Finset.mem_union.mp (h.union.symm ▸ hc)).resolve_right (h.not_right hs))

theorem onSlots : H.onSlots F.slots = F := by
  ext c
  rw [mem_onSlots]
  exact ⟨fun ⟨hc, hs⟩ => h.mem_left hc hs, fun hc => ⟨h.sub hc, slot_of hc⟩⟩

theorem name {r : ℕ} (hr : r ∈ F.slots) : F.name r = H.name r := by
  have e : ∃ k, (r, k) ∈ F := ⟨_, name_mem hr⟩
  have e' : ∃ k, (r, k) ∈ H := ⟨_, h.sub (name_mem hr)⟩
  rw [Face.name, dite_eq_left e, Face.name, dite_eq_left e']
  exact le_antisymm
     (Nat.find_min' e (h.mem_left (Nat.find_spec e') hr))
     (Nat.find_min' e' (h.sub (Nat.find_spec e)))

variable {x y : Col → ℚ}

theorem supports_add (a : F.supports x) (b : G.supports y) : H.supports (x + y) :=
  (a.mono h.sub).add (b.mono h.symm.sub)

theorem white_add (a : F.White x) (b : G.White y) : H.White (x + y) where
  supports := h.supports_add a.supports b.supports
  nonneg c := add_nonneg (a.nonneg c) (b.nonneg c)
  positive r hr := by
    rw [← h.slots_union] at hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨k, hk⟩ := a.positive r h1
      exact ⟨k, add_pos_of_pos_of_nonneg hk (b.nonneg _)⟩
    · obtain ⟨k, hk⟩ := b.positive r h2
      exact ⟨k, add_pos_of_nonneg_of_pos (a.nonneg _) hk⟩

variable {A B : Tokens}

theorem apart (a : A.Fits F) (b : B.Fits G) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h.slots (a.1 _ ha) (b.1 _ hb)

theorem fit (a : A.Fits H) : (A.onSlots F.slots).Fits F := by
  constructor
  · exact fun _ ht => (Tokens.mem_onSlots.mp ht).2
  · intro t ht k l he
    obtain ⟨hA, hs⟩ := Tokens.mem_onSlots.mp ht
    exact h.mem_left (a.2 _ hA _ _ he) hs

theorem split (a : A.Fits H) : A.onSlots F.slots ∪ A.onSlots G.slots = A := by
  ext t
  rw [Finset.mem_union, Tokens.mem_onSlots, Tokens.mem_onSlots, ← and_or_left,
      ← Finset.mem_union, h.slots_union]
  exact and_iff_left_of_imp (a.1 t)

theorem width (a : F.supports x) (b : G.supports y) (w : A.width = x + y) :
    (A.onSlots F.slots).width = x := by
  funext c
  rw [Tokens.width_onSlots, w]
  split
  next hs => rw [Pi.add_apply, b _ (h.not_right hs), add_zero]
  next hs => rw [a _ (fun hc => hs (slot_of hc))]

variable {m n p : Marker}

theorem cut_for (hp : p.For H) : (p.onSlots F.slots).For F :=
  ⟨Finset.inter_eq_right.mpr (hp.1.symm ▸ h.subslots), hp.2.1,
    p.word_onSlots F.slots ▸ h.fit hp.2.2⟩

theorem word_cut (hp : p.For H) :
    (p.onSlots F.slots).word ∪ (p.onSlots G.slots).word = p.word := by
  rw [p.word_onSlots, p.word_onSlots]
  exact h.split hp.2.2

omit h in
private theorem has_word (hm : m.For F) (a : A.Fits F) {t} (ht : t ∈ A) : m.word.Nonempty := by
  obtain ⟨c, hc, _⟩ := Finset.mem_image.mp (a.1 _ ht)
  exact hm.nonempty ⟨c, hc⟩

omit h in
private theorem before_lift {K : Kit} {D : Tokens}
    (hm : m.For F) (sub : m.word ⊆ p.word)
    (a : A.Fits F) (d : D ⊆ A) (bef : K.Before D m.word) : K.Before D p.word := by
  intro t ht b hb
  obtain ⟨x, hx⟩ := has_word hm a (d ht)
  rw [Marker.score_of_mem K hb, ← Marker.score_of_mem K (sub hx)]
  exact bef _ ht _ hx

omit h in
theorem before {K : Kit} (hm : m.For F) (sub : m.word ⊆ p.word)
   (a : A.Fits F) (bef : K.Before A m.word) : K.Before A p.word :=
  before_lift hm sub a (by exact fun _ => id) bef

omit h in
theorem marked {K : Kit} (hm : m.For F) (hn : n.For G) (eqn : m.word ∪ n.word = p.word)
    (a : A.Fits F) (b : B.Fits G) (ka : K.Marked A m) (kb : K.Marked B n) :
    K.Marked (A ∪ B) p := by
  constructor
  · rw [← eqn]
    exact Finset.union_subset_union ka.subset kb.subset
  · have i : m.word ⊆ p.word := eqn ▸ Finset.subset_union_left
    have j : n.word ⊆ p.word := eqn ▸ Finset.subset_union_right
    intro t ht
    obtain ⟨ht, notMem⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_union.mp ht with ha | hb
    · exact before_lift hm i a Finset.sdiff_subset ka.before _
        (Finset.mem_sdiff.mpr ⟨ha, fun ht' => notMem (i ht')⟩)
    · exact before_lift hn j b Finset.sdiff_subset kb.before _
        (Finset.mem_sdiff.mpr ⟨hb, fun ht' => notMem (j ht')⟩)

theorem lane_word (l : Lane) :
    (l.last F).word ∪ (l.last G).word = (l.last H).word := by
  have e : ∀ r ∈ F.slots, (l.last F).token r = (l.last H).token r := by
    intro r hr
    simp [Marker.token, Lane.last, Lane.marker, h.name hr]
  have e' : ∀ r ∈ G.slots, (l.last G).token r = (l.last H).token r := by
    intro r hr
    simp [Marker.token, Lane.last, Lane.marker, h.symm.name hr]
  change F.slots.image _ ∪ G.slots.image _ = H.slots.image _
  rw [Finset.image_congr e, Finset.image_congr e', ← Finset.image_union, h.slots_union]

end Graft
end Supply.Face

end OAI.NumberTheory.Langlands.LatticeModifications
