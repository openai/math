module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Shops
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

/-!
# Tiara associated to a link patch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

open FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {L : Patch l}

def lane (L : Patch l) (d : L.Shop) : Bool :=
  decide (d.val.1 = L.arm)

namespace Fit

variable (h : L.Fit)

def tiara : Tiara L.q.shape L.Shop where
  color d := d.val.2
  dock := center h

lemma tiara_good : h.tiara.Good p where
  onto s := ⟨center h false,Subtype.ext (Finset.mem_singleton.mp s.property).symm⟩
  ordered d := ⟨shop_strict h d, shop_spread h d⟩
  same _ := rfl
  cap_ok := l.cap_ok

lemma slot_lane (h : L.Fit) (d : L.Shop) : L.slot (L.lane d) = d.val.1 := by
  rcases Finset.mem_insert.mp (shop_slot h d) with e|e
  · simp [lane,Patch.slot,e,h.ne]
  · simp [lane,Patch.slot,Finset.mem_singleton.mp e]

lemma lane_center (z) : L.lane (center h z) = z :=
  slot_injective h (h.slot_lane _)

lemma lane_dock (z) : L.lane (h.tiara.dock z) = z :=
  h.lane_center z

end Fit
end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
