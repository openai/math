/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hull
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Plot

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
variable {r : z.Pen p}

/-- Render double-slot arrow from pen. -/
def sail₂ (s t : Slot) (p : HPrime) (r : z.Pen p) :
    (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj :=
  render (z.Live s ∧ z.Live t) _ _ _ _ _ _ r
    (fun st hp => ⟨(z.model_hull₂ hp st.1).fits,z.model_hull₂ hp st.2⟩)

@[legal] lemma legal_sail₂ : Legal z.sail₂ := by unfold sail₂; legal

abbrev Cruise₂ {s t : Slot} (f : (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj)
    (r : z.Pen p) :=
  Plot (z.hull₂ s p) (z.hull₂ t p) f (z.baseboard s) (z.plain s) (z.baseboard t) (z.plain t) r

lemma plot_sail₂ (hp : z.Has p) (hs : z.Live s) (ht : z.Live t)
    (h : r.Sends (z.plain s) (z.plain t)) :
    z.Cruise₂ (z.sail₂ s t p r) r :=
  plot_render ⟨hs,ht⟩ hp ((Wind.sends ..).mpr h) h

/-- Render single-slot arrow from pen; can change modes. -/
def sail (s t : Slot) (p : HPrime) (a b : Mode) (r : z.Pen p) :
    (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj :=
  render (z.Live s ∧ z.Live t) _ _ _ _ _ _ r
    (fun st hp => ⟨(z.model_hull_any hp st.1 a).fits,z.model_hull_any hp st.2 b⟩)

@[legal] lemma legal_sail : Legal z.sail := by unfold sail; legal

/-- Arrow realizes pen on specified model intervals/framings (`Plot`). -/
abbrev Cruise {s t : Slot} {a b : Mode}
    (f : (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj) (r : z.Pen p) :=
  Plot (z.hull s p a) (z.hull t p b) f
    (z.stern s a) (z.bowtop s a) (z.stern t b) (z.bowtop t b) r

lemma plot_sail (hp : z.Has p) (hs : z.Live s) (ht : z.Live t)
    (ha : z.Valid a) (hb : z.Valid b) (h : r.Sends (z.berth s a) (z.berth t b)) :
    z.Cruise (z.sail s t p a b r) r := by
  have : Plot _ _ (z.sail s t p a b r) _ _ _ _ r :=
    plot_render ⟨hs,ht⟩ hp
      ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
      ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
  rwa [z.stow_valid ha,z.stow_valid hb] at this

variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

/-- Restriction (single). -/
def clipHull (s t p a) := z.sail s t p a a 1
/-- Restriction (double). -/
def clipHull₂ (s t p) := z.sail₂ s t p 1

@[legal] theorem legal_clipHull : Legal z.clipHull := by unfold clipHull; legal
@[legal] theorem legal_clipHull₂ : Legal z.clipHull₂ := by unfold clipHull₂; legal

include hp hs
lemma plot_clipHull₂ (l : t ≤ s) : z.Cruise₂ (z.clipHull₂ s t p) 1 :=
  z.plot_sail₂ hp hs (hs.mono l) (Rod.sends_one.mpr (z.berth_mono l _))

include ha
lemma plot_clipHull (l : t ≤ s) : z.Cruise (z.clipHull s t p a) 1 :=
  z.plot_sail hp hs (hs.mono l) ha ha (Rod.sends_one.mpr (z.berth_mono l _))

lemma clipHull_self : z.clipHull s s p a = Hom.id _ :=
  (z.plot_clipHull hp hs ha le_rfl).eq (z.model_hull hp hs ha).idPlot rfl

lemma clipHull_comp {u} (l : t ≤ s) (k : u ≤ t) :
    (z.clipHull t u p a).comp (z.clipHull s t p a) = z.clipHull s u p a :=
  ((z.plot_clipHull hp (hs.mono l) ha k).comp (z.plot_clipHull hp hs ha l)).eq
    (z.plot_clipHull hp hs ha (k.trans l)) (one_mul _)

lemma clipHull_surj (l : t ≤ s) : (z.clipHull s t p a).Surjective := by
  refine (z.plot_clipHull hp hs ha l).surj
    (z.model_hull hp hs ha) (z.model_hull hp (hs.mono l) ha) ?_
  rw [Rod.one_send,bowtop, ← z.berth_pad l a, Wind.sup,ghost_wind]
  exact sup_le le_sup_right ((z.ghost_stern ..).trans le_sup_left)

end Boat
end OAI.NumberTheory.RankCircuits.Square
