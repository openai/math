module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Tradition
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit

/-!
# Cuff respects slot separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A : Tokens}

abbrev tint (S : Scheme) (s : ℕ) : Face := S.shape.onSlots {s}

namespace Legible

variable (h : S.Legible d T) {t : Token}
include h

lemma band_ray (a : t ∈ T.kit.tokens) : band t ⊆ S.tint t.slot := by
  obtain ⟨p,m,c⟩ := Tray.tokens_iff.mp a
  unfold tint
  rw [← h.shape p m]
  exact band_sub c

lemma dust_shape (a : t ∈ T.kit.tokens) {F} (e : t.kind = .dust F) :
    F = S.tint t.slot := by
  obtain ⟨p,m,c⟩ := Tray.tokens_iff.mp a
  unfold tint
  rw [← h.shape p m]
  exact (c.dust e).1

lemma n (a : t ∈ T.kit.tokens) : t.addr.n = d.n := by
  obtain ⟨p,m,c⟩ := Tray.tokens_iff.mp a
  rw [← h.draft p m]
  exact c.n

lemma slot (a : t ∈ T.kit.tokens) {x} (mem : x ∈ (S.stroke d t).badges) :
    x.slot = t.slot :=
  mem_singleton.mp (Face.mem_onSlots.mp (h.band_ray a (Stroke.col_mem mem))).2

lemma grain_slots (a : t ∈ T.kit.tokens) {Y} (y : Y ∈ (S.stroke d t).grains) :
    Y.slots = {t.slot} := by
  have e := fun x (m : x ∈ Y) => h.slot a (Stroke.grains_sub y m)
  obtain ⟨_,_,rfl⟩ := mem_image.mp y
  rw [Badges.slots,image_congr e]
  exact image_const (Stroke.grain_ne _ _) _

lemma slots_base (a : A ⊆ T.kit.tokens) : (S.base d A).slots = A.slots := by
  ext s
  simp only [Badges.slots, mem_image, Tokens.mem_slots]
  constructor
  · rintro ⟨b,p,rfl⟩
    obtain ⟨t,m,p⟩ := mem_biUnion.mp p
    exact ⟨_,m,(h.slot (a m) (Stroke.paid_sub p)).symm⟩
  · rintro ⟨t,m,rfl⟩
    obtain ⟨b,p⟩ := (S.stroke d t).paid_ne
    exact ⟨_,mem_biUnion.mpr ⟨_,m,p⟩,h.slot (a m) (Stroke.paid_sub p)⟩

lemma slots_dust (a : A ⊆ T.kit.tokens) {Y} (m : Y ∈ S.dust d A) :
    Y.slots ⊆ A.slots := by
  obtain ⟨t,p,g⟩ := mem_biUnion.mp m
  rw [h.grain_slots (a p) g]
  exact singleton_subset_iff.mpr (Tokens.slot_mem p)

lemma slots_cell (a : A ⊆ T.kit.tokens) : (S.cell d A).slots = A.slots := by
  change (S.base d A).slots ∪ (S.dust d A).biUnion Badges.slots = _
  rw [h.slots_base a, union_eq_left]
  exact biUnion_subset.mpr fun _ => h.slots_dust a

lemma slotSplit {N : Ac.{0}} [Tensor N] {w : Dust.Weave N Badge}
    (s : w.Separates T.badges) : (S.book d w).SlotSplit T.kit.tokens := by
  intro A D E p e dis
  apply s (S.join d p) (h.fits e)
  rwa [h.slots_cell (p.left.trans e), h.slots_cell (p.right.trans e)]

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
