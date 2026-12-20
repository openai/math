/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Spool
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

@[internal] abbrev bowtop (s : Slot) (a : Mode) : z.soil p := z.stroke 2 ◃ z.berth s a
@[internal] abbrev stern (s : Slot) (a : Mode) : z.soil p := z.stroke 6 ◃ z.berth s a
@[internal] abbrev baseboard (s : Slot) : z.soil p := z.stroke 8 ◃ z.plain s

lemma ghost_for (s a) (w : z.Wind p) : z.ghost s ≤ w ◃ z.berth s a := by
  rw [← z.ghost_wind s w]; exact w.mono (z.ghost_le ..)

lemma ghost_stern (s a) : z.ghost s ≤ z.stern (p := p) s a := z.ghost_for ..

lemma stroke_four_two (K : z.soil p) : z.stroke 4 ◃ z.stroke 2 ◃ K = z.stroke 6 ◃ K := by
  rw [← Wind.mul, ← stroke_add]; norm_num

open Classical

/-- Double slot: canonical lattice window (strokes 0–8). -/
def hull₂ (s : Slot) (p : HPrime) : z.Stage :=
  z.theater (z.baseboard (p := p) s) (z.plain s)

@[legal] lemma legal_hull₂ : Legal z.hull₂ := by unfold hull₂; legal

lemma model_hull₂ (hp : z.Has p) (hs : z.Live s) :
    Model (z.hull₂ s p) (z.baseboard (p := p) s) (z.plain s) :=
  z.theater_model hp (z.sea_plain hp hs) (z.gust_le ..) (z.plain_roof (z.ghost_for ..))

/-- Single slot: mode lattice window (strokes 2–6), with fallback
for modes via `stow`, and section replacement outside live range. -/
def hull (s : Slot) (p : HPrime) (a : Mode) : z.Stage :=
  if z.Live s then
    z.theater (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a))
  else z.stageY p s.mu

@[legal] lemma legal_hull : Legal z.hull := by unfold hull; legal

lemma hull_off (h : ¬ z.Live s) (p a) : z.hull s p a = z.stageY p s.mu := ite_eq_right h

lemma model_hull_any (hp : z.Has p) (hs : z.Live s) (a) :
    Model (z.hull s p a) (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a)) := by
  rw [hull,ite_eq_left hs]
  exact z.theater_model hp
    (z.sea_berth hp hs (z.light_stow a) (by norm_num))
    (z.stroke_anti (by norm_num) _)
    ((z.stroke_le hp hs (z.light_stow a) (by trop) (by norm_num)).trans
      (z.plain_roof (z.ghost_stern ..)))

lemma model_hull (hp : z.Has p) (hs : z.Live s) (ha : z.Valid a) :
    Model (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a) := by
  have := z.model_hull_any hp hs a; rwa [z.stow_valid ha] at this

end Boat
end OAI.NumberTheory.RankCircuits.Square
