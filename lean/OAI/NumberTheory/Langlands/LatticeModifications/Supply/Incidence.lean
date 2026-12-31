module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
# Physical incidence

Provenance, restriction and disjointness. Names make tray lookups
well behaved. Erasing zoom preserves inventories exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Finset

theorem Request.badge_injective : Function.Injective Request.badge :=
  fun _ _ h => Request.enc.injective (congrArg Badge.id h)

namespace Token

variable {t : Token} {d : Draft} {b : Badge} {j : Badges}

theorem base_core (h : b ∈ t.base d) :
    ∃ c q, b = (Request.core t 1 0 c q).badge := by
  cases t with | mk _ _ k =>
    cases k <;> simp only [base, markBadge, mainMark, mem_singleton, mem_image] at h
    · exact ⟨_,_,h⟩
    · obtain ⟨_,_,e⟩ := h
      exact ⟨_,_,e.symm⟩
    · exact ⟨_,_,h⟩

theorem grains_eq (h : j ∈ t.grains d) :
    ∃ F i, t.kind = .dust F ∧ i < d.count F.card ∧
      j = F.image (fun c => (Request.core t 0 i c (d.grain F.card)).badge) := by
  unfold grains at h
  split at h
  · obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact ⟨_,i,by assumption,mem_range.mp hi,e.symm⟩
  · simp at h

theorem grain_core (h : j ∈ t.grains d) (hb : b ∈ j) :
    ∃ i c q, b = (Request.core t 0 i c q).badge := by
  obtain ⟨_,i,_,_,rfl⟩ := grains_eq h
  obtain ⟨_,_,e⟩ := mem_image.mp hb
  exact ⟨_,_,_,e.symm⟩

theorem all_core (h : b ∈ t.allBadges d) :
    ∃ p i c q, b = (Request.core t p i c q).badge := by
  rcases mem_union.mp h with h|h
  · exact ⟨_,_,base_core h⟩
  · obtain ⟨j,h,hb⟩ := mem_biUnion.mp h
    exact ⟨_,grain_core h hb⟩

theorem all_unique {t' d'} (h : b ∈ t.allBadges d) (h' : b ∈ t'.allBadges d') : t = t' := by
  obtain ⟨_,_,_,_,e⟩ := all_core h
  obtain ⟨_,_,_,_,e'⟩ := all_core h'
  cases Request.badge_injective (e.symm.trans e')
  rfl

variable {l : Lane} (ht : l.Listed t)
include ht

theorem grain_nonempty (h : j ∈ t.grains d) : j.Nonempty := by
  obtain ⟨_,_,e,_,rfl⟩ := grains_eq h
  exact (ht.dust_nonempty e).image _

theorem base_slot (h : b ∈ t.base d) : b.col ∈ l.shape ∧ b.slot = t.slot := by
  cases t with | mk _ _ k =>
    cases k <;> simp only [base, markBadge, mem_singleton, mem_image] at h
    · subst b; exact ⟨(ht.step rfl).1,rfl⟩
    · obtain ⟨_,hc,rfl⟩ := h
      rw [(ht.dust rfl).1] at hc
      exact Face.onSlots_singleton.mp hc
    · subst b; exact ⟨(ht.mark rfl).1,rfl⟩

theorem grain_slot (h : j ∈ t.grains d) (hb : b ∈ j) : b.col ∈ l.shape ∧ b.slot = t.slot := by
  obtain ⟨_,_,e,_,rfl⟩ := grains_eq h
  obtain ⟨_,hc,rfl⟩ := mem_image.mp hb
  rw [(ht.dust e).1] at hc
  exact Face.onSlots_singleton.mp hc

theorem all_slot (h : b ∈ t.allBadges d) : b.col ∈ l.shape ∧ b.slot = t.slot := by
  rcases mem_union.mp h with h|h
  · exact base_slot ht h
  · obtain ⟨_,hj,hb⟩ := mem_biUnion.mp h
    exact grain_slot ht hj hb

end Token

variable {t : Token} {b : Badge} {j : Badges} {p : Ticket}

theorem Ticket.badge_spec (hb : b ∈ p.badges) :
    b.lane = p.name ∧ b.col ∈ p.shape ∧ ∃ r : Request, b = r.badge := by
  rcases mem_union.mp hb with h|h
  · obtain ⟨t,ht,hb⟩ := mem_biUnion.mp h
    have l := Lane.listed ht
    have s := t.all_slot l hb
    obtain ⟨_,_,_,_,rfl⟩ := t.all_core hb
    exact ⟨l.name,s.1,_,rfl⟩
  · rcases mem_union.mp h with h|h
    · obtain ⟨_,hc,h⟩ := mem_biUnion.mp h
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      obtain ⟨_,_,rfl⟩ := mem_image.mp h
      exact ⟨rfl,hc,_,rfl⟩
    · obtain ⟨_,hh,rfl⟩ := mem_image.mp h
      obtain ⟨_,l,c⟩ := mem_filter.mp hh
      exact ⟨l,c,_,rfl⟩

namespace Tray

variable {T T' : Tray} {A B : Tokens}

theorem badges_mono (s : T ⊆ T') : T.badges ⊆ T'.badges :=
  biUnion_subset_biUnion_of_subset_left _ s

theorem badges_eraseZoom (T : Tray) : T.eraseZoom.badges = T.badges := by
  simp only [eraseZoom, badges, image_biUnion]
  rfl

theorem Names.badge (n : T.Names) (h : b ∈ T.badges) :
    T.lookup b.lane ∈ T ∧ b ∈ (T.lookup b.lane).badges := by
  obtain ⟨p,hp,hb⟩ := mem_biUnion.mp h
  rw [(Ticket.badge_spec hb).1, n.lookup hp]
  exact ⟨hp,hb⟩

theorem micro_eq (n : T'.Names) (s : T ⊆ T') (h : b ∈ T.badges) : T.micro b = T'.micro b := by
  obtain ⟨p,hp,hb⟩ := mem_biUnion.mp h
  simp only [micro, zoom, (Ticket.badge_spec hb).1, n.lookup (s hp), (n.mono s).lookup hp]

theorem Names.allBadges (n : T.Names) (ht : t ∈ T.kit.tokens) :
    t.allBadges (T.lookup t.addr.lane).draft ⊆ T.badges := by
  obtain ⟨hp,hl⟩ := n.listed ht
  intro _ h
  exact mem_biUnion.mpr ⟨_,hp,mem_union_left _ (mem_biUnion.mpr ⟨t,hl.mem,h⟩)⟩

theorem base_mono (T : Tray) : Monotone T.base :=
  fun _ _ => biUnion_subset_biUnion_of_subset_left _

theorem dust_mono (T : Tray) : Monotone T.dust :=
  fun _ _ => biUnion_subset_biUnion_of_subset_left _

@[simp] theorem base_empty (T : Tray) : T.base ∅ = ∅ := by simp [base]

@[simp] theorem dust_empty (T : Tray) : T.dust ∅ = ∅ := by simp [dust]

theorem base_union (T : Tray) (A B) : T.base (A ∪ B) = T.base A ∪ T.base B :=
  union_biUnion

theorem dust_union (T : Tray) (A B) : T.dust (A ∪ B) = T.dust A ∪ T.dust B :=
  union_biUnion

theorem base_eq (n : T'.Names) (s : T ⊆ T') (a : A ⊆ T.kit.tokens) :
    T.base A = T'.base A :=
  biUnion_congr rfl fun _ h => by rw [lookup_eq n s (a h)]

theorem dust_eq (n : T'.Names) (s : T ⊆ T') (a : A ⊆ T.kit.tokens) :
    T.dust A = T'.dust A :=
  biUnion_congr rfl fun _ h => by rw [lookup_eq n s (a h)]

theorem Names.base_sub (n : T.Names) (a : A ⊆ T.kit.tokens) : T.base A ⊆ T.badges := by
  intro _ h
  obtain ⟨_,ht,h⟩ := mem_biUnion.mp h
  exact n.allBadges (a ht) (mem_union_left _ h)

theorem Names.dust_sub (n : T.Names) (a : A ⊆ T.kit.tokens) :
    T.dust A ⊆ T.badges.powerset := by
  intro _ h
  obtain ⟨_,ht,h⟩ := mem_biUnion.mp h
  apply mem_powerset.mpr
  intro _ hb
  exact n.allBadges (a ht) (mem_union_right _ (mem_biUnion.mpr ⟨_,h,hb⟩))

theorem apart (h : j ∈ T.dust B) (A) : Disjoint (T.base A) j := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp h
  apply disjoint_left.mpr
  intro _ hb hj
  obtain ⟨_,_,hb⟩ := mem_biUnion.mp hb
  obtain ⟨_,_,e⟩ := Token.base_core hb
  obtain ⟨_,_,_,e'⟩ := Token.grain_core h hj
  cases Request.badge_injective (e.symm.trans e')

theorem base_disjoint (T : Tray) (d : Disjoint A B) : Disjoint (T.base A) (T.base B) := by
  apply disjoint_left.mpr
  intro _ ha hb
  obtain ⟨_,ht,ha⟩ := mem_biUnion.mp ha
  obtain ⟨_,hu,hb⟩ := mem_biUnion.mp hb
  obtain ⟨_,_,e⟩ := Token.base_core ha
  obtain ⟨_,_,e'⟩ := Token.base_core hb
  cases Request.badge_injective (e.symm.trans e')
  exact disjoint_left.mp d ht hu

theorem Names.dust_disjoint (n : T.Names) (a : A ⊆ T.kit.tokens) (d : Disjoint A B) :
    Disjoint (T.dust A) (T.dust B) := by
  apply disjoint_left.mpr
  intro _ ha hb
  obtain ⟨_,ht,ha⟩ := mem_biUnion.mp ha
  obtain ⟨_,hu,hb⟩ := mem_biUnion.mp hb
  obtain ⟨_,hk⟩ := Token.grain_nonempty (n.listed (a ht)).2 ha
  obtain ⟨_,_,_,e⟩ := Token.grain_core ha hk
  obtain ⟨_,_,_,e'⟩ := Token.grain_core hb hk
  cases Request.badge_injective (e.symm.trans e')
  exact disjoint_left.mp d ht hu

end Tray
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
