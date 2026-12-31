module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore

/-! # Checking a preparation for formal soundness year by year -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply

namespace Script.Record

variable {S : Script}

/-- A record with coherent arithmetic choices.
Unlike `Patch.OK`, this is not about solving any agenda. -/
structure Sound (x : S.Record) : Prop where
  names : x.tray.Names
  on_tray : x.plan.On x.tray.sigils

/-- x enlarges y as a record. No check on the scales here. -/
structure Enlarges (x y : S.Record) : Prop where
  sub : y.tray ⊆ x.tray
  agrees (w) : w ⊆ y.tray.sigils → x.plan w = y.plan w

theorem Enlarges.refl (x : S.Record) : x.Enlarges x :=
  ⟨Finset.Subset.refl _,fun _ _ => rfl⟩

end Script.Record

namespace Theme.Patch.OK

variable {I : Type} {S : Theme I} {U : UFrame I}
  {A B : S.Patch} {d e : Deck U} {x y : S.Records}

theorem sound (h : A.OK d x) (v : d.Valid) :
    ∀ᶠ i in U.f, (x i).Sound := by
  filter_upwards [h.tray,h.on] with i ht ho
  constructor
  · change (x.tray i).Names
    rw [ht]
    intro t ht s hs he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    exact congrArg (fun a => a.ticket i) (v.names ha hb he)
  · change (x i).plan.On (x.tray i).sigils
    rwa [ht]

theorem enlarges (h : A.OK d x) (k : B.OK e y) (hs : d ⊆ e) (ha : Agree d x y) :
    ∀ᶠ i in U.f, (y i).Enlarges (x i) := by
  filter_upwards [h.tray,k.tray,ha] with i hx hy hi
  constructor
  · change x.tray i ⊆ y.tray i
    rw [hx,hy]
    exact Finset.image_subset_image hs
  · exact fun w hw => (hi w (hx ▸ hw)).symm

end Theme.Patch.OK
end OAI.NumberTheory.Langlands.LatticeModifications
