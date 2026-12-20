module

public import OAI.NumberTheory.RankCircuits.Freeze.Lubricant

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Cruise
variable (R : Cruise z)

def showboat (p : Pano z) : z.High.Pt :=
  z.forward.map' ((R.bow p).clip (topS.res amplitude))
    ⟨_,by rtrop only,Pt.clip_box _ (by rtrop only)⟩

@[legal] theorem legal_showboat : Legal R.showboat := by
  unfold showboat bow tack pair clocks
  legal

/-- Horizontal convention. -/
def phon (p : Pano z) : z.High.Pt := R.showboat (pan true p)

namespace Presto
variable {R} (h : R.Presto)
include h

theorem amp {p} (a : NS p) :
    (R.bow p).box (topS.res amplitude) := by
  obtain ⟨_,v,_⟩ := h.played
  exact (Arena.Obj.Iso.box ..).mpr ((v.node a).visored.mono (by rtrop))

theorem ashore {p} (a : NS p) :
    R.showboat p = z.forward (R.bow p) := by
  rw [showboat,Arena.Obj.Drop.map',(h.amp a).clip]

theorem float {p} (a : NS p) :
    (R.ear true p).Fits gS :=
  ⟨_,by rtrop,h.amp (ns_pan true a)⟩

theorem phon {p} (a : NS p) :
    R.phon p = z.forward (R.ear true p) :=
  h.ashore (ns_pan true a)

theorem phon_mirror : HMirror R.phon := by
  intro p q a b
  rw [h.phon a,h.phon b]
  rtrop only [z.forward.d (h.float a) (h.float b),h.mirror true a b,a.hdist b]

theorem express (l : Low s) {p} (a : NS p) :
    (z.express l).Link (R.showboat p) (z.onto l (R.bow p)) := by
  rw [h.ashore a]
  obtain ⟨_,v,_⟩ := h.played
  exact (Archive.exposed_motion l (v.exposed l a) _).link

theorem embark {p} (a : NS p) : Embark (R.showboat p) := by
  have i : (R.showboat p).box (gS.res amplitude) := by
    rw [h.ashore a]
    have k : Arena.Tracks (topS.res amplitude) (gS.res amplitude) := by rtrop only [z.forward.le]
    exact z.forward.box k (h.amp a)
  obtain ⟨X,p,b,u⟩ := z.express_witness _ (h.express low0_low a) (by trop) (by trop) i
  exact ⟨X,p,b,by rtrop only [u]⟩

theorem booked (l : Low s) {p} (a : NS p) :
    ∃ c, (z.roofTube l).Ticket (R.C.high (R.showboat p)) (R.fore l p) c :=
  R.C.booked (h.express l a) (h.embark a)

theorem stage_raw {p} (a : NS p) {X : CargoFlag z} (r : VF.Ready z X)
    {x} (b : z.High.Projects X x)
    (k : (x.d (R.C.high (R.showboat p))).val ≺ (Q 2050)⁻¹) :
    R.Staged p X := by
  refine ⟨r,?_⟩
  intro s l
  obtain ⟨y,q,_,e⟩ := booked_raw l b (by rtrop only [r.height,z.highCost_floor b.fits])
  obtain ⟨_,f⟩ := h.booked l a
  rw [e.d f] at k
  exact ⟨y,q,k⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
