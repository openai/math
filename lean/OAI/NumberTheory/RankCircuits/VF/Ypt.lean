/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Dawn
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable {z : Archive}

/-- `Y` through gS, clipped to be defined without assuming Dawn. -/
def Output.Ypt (o : Output z) (s : Slot) : (z.stageView s).Pt :=
  (z.stageView s).project ((o.Y s).clip amplitude) (Flag.fits_clip (by trop) (by trop))

@[legal] theorem Output.legal_Ypt : Legal (@Output.Ypt z) := by unfold Ypt; legal

variable [PlaceAPI] {o : Output z} {s : Slot}

namespace Dawn

theorem Ypt (d : Dawn o) (s) : (z.stageView s).Projects (o.Y s) (o.Ypt s) := by
  unfold Output.Ypt
  have b := d.boxY s
  simp only [b.clip]
  exact (z.stageView s).projects_project _ _

variable (d : Dawn o)
include d

theorem criticalCut (hs : s.Good pin) (hw : Wide s.mu) (u) :
    (((o.K s.mu).cut u).leak ((o.Y s).cut u) +
     ((o.Y s).cut u).leak ((o.K s.mu).cut u)) / z.main.G.res s.mu =ₐ[z.main.G.res gS.v] 0 := by
  have e := d.ev hs hw.sized u
  rw [z.main.ev_self (by trop)] at e
  have i : ∀ (a : (z.main.X s).Sub), (Hom.id _).image a = a := by
    intro a; ext; simp [Hom.mem_image]
  rw [i] at e
  have f := e.tiny
  have t : ((o.K s.mu).cut u).leak ((o.Y s).cut u) /
      z.main.G.res s.mu =ₐ[z.main.G.res gS.v] 0 := by rtrop
  have l := d.lengthK hs hw u
  rw [add_div]
  unfold Sub.leak at *
  rw [inf_comm ((o.Y s).cut u)]
  rw [sub_div] at t
  rw [sub_div, sub_div]
  trop only [t,l]

theorem criticalD (hs : s.Good pin) (hw : Wide s.mu) :
    (o.K s.mu).d₁ (o.Y s) / z.main.G.res s.mu =ₐ[z.main.G.res gS.v] 0 := by
  layer t

  rcases le_or_gt t (-amplitude) with h|h
  · left
    rw [(d.boxY s).low h,(d.boxK s.mu).low h]
    simp
  rcases le_or_gt t amplitude with k|k
  · exact Or.inr ⟨d.criticalCut hs hw _,by rtrop⟩
  left
  rw [(d.boxY s).high k,(d.boxK s.mu).high k]
  simp

theorem YptK (hs : s.Good pin) (hw : Wide s.mu) :
    (z.stageView s).Projects (o.K s.mu) (o.Ypt s) := by
  refine ⟨(d.boxK _).fits (by trop), Eq.trans ?_ (d.Ypt s).eq⟩
  rw [(z.stageView s).project_eq]
  change gS.Tiny ((_ / (z.stageView s).unit).val)
  rw [z.unit_stageView (by trop)]
  rtrop only [d.criticalD hs hw]


end Dawn
end OAI.NumberTheory.RankCircuits.VF
