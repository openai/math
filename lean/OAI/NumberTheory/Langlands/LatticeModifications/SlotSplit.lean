module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Slots in token books
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Finset

namespace Tokens
variable {A D : Tokens} {F : Face}

/-- Slots used. -/
def slots (A : Tokens) : Finset ℕ := A.image Token.slot

theorem mem_slots {s} : s ∈ A.slots ↔ ∃ t ∈ A, t.slot = s := mem_image

theorem slot_mem {t} (h : t ∈ A) : t.slot ∈ A.slots :=
  mem_slots.mpr ⟨_,h,rfl⟩

theorem slots_mono (s : A ⊆ D) : A.slots ⊆ D.slots := image_subset_image s

theorem slots_union (A D : Tokens) : slots (A ∪ D) = A.slots ∪ D.slots :=
  image_union ..

theorem Fits.slots (a : A.Fits F) : A.slots ⊆ F.slots := by
  intro s t
  obtain ⟨_,h,rfl⟩ := mem_slots.mp t
  exact a.1 _ h

theorem slots_onSlots (A : Tokens) (S) : (A.onSlots S).slots = A.slots ∩ S := by
  ext s
  simp only [mem_inter, mem_slots, mem_onSlots]
  constructor
  · rintro ⟨_,⟨h,k⟩,rfl⟩; exact ⟨⟨_,h,rfl⟩,k⟩
  · rintro ⟨⟨_,h,rfl⟩,k⟩; exact ⟨_,⟨h,k⟩,rfl⟩

theorem disjoint_of_slots (d : Disjoint A.slots D.slots) : Disjoint A D :=
  disjoint_left.mpr fun _ h k => disjoint_left.mp d (slot_mem h) (slot_mem k)

theorem disjoint_fits {G} (d : Disjoint F.slots G.slots)
    (a : A.Fits F) (b : D.Fits G) : Disjoint A D :=
  disjoint_of_slots (d.mono a.slots b.slots)

end Tokens

theorem Marker.slots_word (m : Marker) : m.word.slots = m.slots := by
  simp only [Tokens.slots, Marker.word, image_image]
  exact image_id

theorem Token.base_nonempty {l : Lane} {t} (ht : l.Listed t) (d) : (t.base d).Nonempty := by
  cases t with | mk _ _ k =>
    cases k <;> simp only [Token.base]
    · exact singleton_nonempty _
    · exact (ht.dust_nonempty rfl).image _
    · exact singleton_nonempty _

namespace Tray.Names

variable {T : Tray} (n : T.Names) {A : Tokens}

include n

theorem slots_base (a : A ⊆ T.kit.tokens) : (T.base A).slots = A.slots := by
  ext s
  simp only [Badges.slots, mem_image, Tokens.mem_slots]
  constructor
  · rintro ⟨b,h,rfl⟩
    obtain ⟨t,tA,h⟩ := mem_biUnion.mp h
    exact ⟨_,tA,(Token.base_slot (n.listed (a tA)).2 h).2.symm⟩
  · rintro ⟨t,tA,rfl⟩
    have lt := (n.listed (a tA)).2
    obtain ⟨b,h⟩ := Token.base_nonempty lt (T.lookup t.addr.lane).draft
    exact ⟨_,mem_biUnion.mpr ⟨_,tA,h⟩,(Token.base_slot lt h).2⟩

theorem slots_dust (a : A ⊆ T.kit.tokens) {j : Badges} (h : j ∈ T.dust A) :
    j.slots ⊆ A.slots := by
  obtain ⟨t,tA,h⟩ := mem_biUnion.mp h
  intro s hs
  obtain ⟨_,h',rfl⟩ := mem_image.mp hs
  exact Tokens.mem_slots.mpr ⟨_,tA,(Token.grain_slot (n.listed (a tA)).2 h h').2.symm⟩

theorem slots_cell (a : A ⊆ T.kit.tokens) : (T.cell A).slots = A.slots := by
  change (T.base A).slots ∪ (T.dust A).biUnion Badges.slots = _
  rw [n.slots_base a, union_eq_left]
  exact biUnion_subset.mpr fun _ h => n.slots_dust a h

end Tray.Names
end OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply

variable {N : Ac.{0}} [Tensor N]

/-- Exact tensor separation across slots. -/
def Book.SlotSplit (b : Book N Token) (W : Tokens) : Prop :=
  ∀ {A D E : Tokens}, CatWords A D E → E ⊆ W → Disjoint A.slots D.slots →
    (b.mul A D E).IsIso

theorem Supply.Tray.slotSplit {T : Tray} (n : T.Names)
    {w : Dust.Weave N Badge} (s : w.Separates T.badges) :
    (T.weaveBook w).SlotSplit T.kit.tokens := by
  intro A D E p e d
  apply s (n.join p e) (n.fits e)
  rwa [n.slots_cell (p.left.trans e), n.slots_cell (p.right.trans e)]

end OAI.NumberTheory.Langlands.LatticeModifications

