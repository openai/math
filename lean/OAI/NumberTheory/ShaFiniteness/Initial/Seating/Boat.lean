module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Paint
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Signal
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.CastOff

/-!
# Seated flotilla press
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]

theorem seated (hc : z.press.toPlant.Colored) (t : Printing z.sheets)
    [Fair (z.boat t z.flotilla)] :
    (z.boat t z.flotilla).press.Seated := by
  let b := z.boat t z.flotilla
  intro p hp I _ _ e he
  obtain ⟨c,hc⟩ := hc _ ((z.label_mem z.v p).mp hp) _ (z.seatTag_admit hp e (by standardize with he; exact he))
  refine ⟨c,hc.dim,?_⟩
  intro s m hs hm i
  let f := seatPoint (e ★(i))
  have pick : b.Picking c {i} (b.prune (b.placeFlag f)) := by
    intro o U x l h
    obtain ⟨y,hy,e,k⟩ := z.seat_signal hp (e:=e) (by standardize with he; exact he) hc i l h
    exact ⟨y,hy,e,k.filter_mono (z.deep_sonar ..)⟩
  have k := b.cruise_note hp hs hm hm (b.note_mask f s) (b.prune_sends ..)
  exact pick.paints k.paints k.source

end Run
end OAI.NumberTheory.EllipticRank.Casting
