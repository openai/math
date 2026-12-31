module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Muzzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-! Station slot differs only in starter. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Stereo
variable {S : Theme I} {t : Twin}

theorem mute_slot {F G : Face} {A : Finset ℕ} (e : G.onSlots A = F)
    (m : S.Records) (U : UFrame I) :
    Muzzle (m.station U F) ((m.station U G).onSlots A) := by
  subst F
  exact ⟨_,rfl⟩

theorem mute_l (h : t.Good) (m : S.Records) (U : UFrame I) :
    Muzzle (m.station U t.fx) ((m.station U t.face).onSlots {t.x}) :=
  mute_slot h.fx _ _

theorem mute_r (h : t.Good) (m : S.Records) (U : UFrame I) :
    Muzzle (m.station U t.fy) ((m.station U t.face).onSlots {t.y}) :=
  mute_slot h.fy _ _

