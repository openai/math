module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning

/-!
# Packet pays one fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {F : Face} {A : Tokens}

lemma grain_pairs : (S.dust d A : Set Badges).Pairwise Disjoint := by
  intro Y y Z z n
  obtain ⟨u,_,g⟩ := mem_biUnion.mp y
  obtain ⟨v,_,h⟩ := mem_biUnion.mp z
  rcases eq_or_ne u v with rfl|e
  · obtain ⟨_,_,rfl⟩ := mem_image.mp g
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact Stroke.grain_disjoint _ fun r => n (congrArg _ r)
  exact (Stroke.fresh e).mono (Stroke.grains_sub g) (Stroke.grains_sub h)

def tariff (S : Scheme) (c : Col) : Strings.Tuning where
  arity := S.arity
  width Y := width Y c

namespace Packet

variable {s : ℕ} (pack : S.Packet d T s A)
include pack

lemma grain {c} (k : c ∈ S.tint s) (a : t ∈ snow A)
    {Y} (g : Y ∈ (S.stroke d t).grains) :
    (S.tariff c).width Y = (S.stroke d t).bite := by
  change width Y c = _
  rw [(pack.parcel a).grain g,ray,ite_eq_left k]

lemma fee (f : s ∈ F.slots) {c} (k : c ∈ S.tint s) (p : 0 < S.margin d A) :
    Strings.Fee (T.shelf F) s (S.tint s) (S.cell d A) (S.price d A) (S.tariff c) where
  base := ⟨pack.legible.base pack.valid,f,by
    change (S.base d A).slots = _
    rw [pack.legible.slots_base pack.valid]
    rw [Tokens.slots,image_congr pack.slot]
    exact image_const pack.nonempty _⟩
  slots := by
    rw [Face.slots,image_congr (g := fun _ => s) (fun _ m => (Face.onSlots_singleton.mp m).2)]
    exact image_const pack.tint_ne _
  width_base := pack.pays
  grains := by
    obtain ⟨_,a⟩ := pack.owes
    obtain ⟨_,g⟩ := (pack.parcel a).nonempty
    exact ⟨_,mem_biUnion.mpr ⟨_,snow_sub _ a,g⟩⟩
  each _ y := ⟨mem_powerset.mp (pack.legible.dust pack.valid y),f,by
    obtain ⟨_,m,g⟩ := mem_biUnion.mp y
    rw [pack.legible.grain_slots (pack.valid m) g,pack.slot _ m]⟩
  width_grains _ y := by
    obtain ⟨_,a,g⟩ := flake y
    rw [pack.grain k a g]
    exact (pack.parcel a).grain g
  lags _ y := pack.legible.dust_lags pack.valid y
  disj _ y := clean y
  pairs := grain_pairs
  grain_pos _ y := by
    obtain ⟨_,a,g⟩ := flake y
    rw [pack.grain k a g]
    exact Stroke.bite_pos (S.valid ..)
  surplus := sub_pos.mp ((pack.margin_eq k).symm ▸ p : 0 < S.price d A - S.debit d A c)

end Packet
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
