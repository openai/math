/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Tariff
public import OAI.NumberTheory.RankCircuits.Reel.Into

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX VF Tunnel ScaleSeq
set_option synthInstance.maxSize 4096
variable [PlaceAPI] [Rails]
variable (z : Archive) {s : Slot}

attribute [local instance] Rails.wealth

/-- Plain high-pool tickets upstairs. -/
def roofTube (l : Low s) : Arena.Tube z.High (z.Pool s) :=
  (z.hReg l).bar.tube (Rails.good _) (Rails.ready _ (by legal))

/-- Local low-pool tickets downstairs. -/
def localTube (l : Low s) : Arena.Tube (z.stageView s) (z.Pool s) :=
  (z.lReg l).bar.tube (Rails.good _) (Rails.ready _ (by legal))

def express (l : Low s) : Arena.Tube z.High (z.Pool s) :=
  z.roofTube l

@[legal] theorem legal_roofTube : Legal (@roofTube _ _ z) := by
  legal_intro I s hs l hl
  unfold roofTube
  exact Bar.plot_tube (Rails.ready _ (by legal))

@[legal] theorem legal_localTube : Legal (@localTube _ _ z) := by
  legal_intro I s hs l hl
  unfold localTube
  exact Bar.plot_tube (Rails.ready _ (by legal))

@[legal] theorem legal_express : Legal (@express _ _ z) := by unfold express; legal


def ferry (l : Low s) (x : z.Zg.Pt) : (z.Pool s).Pt :=
  (z.express l).ship (z.into x)

@[legal] theorem legal_ferry : Legal (fun s (l : Low s) => z.ferry l) := by unfold ferry; legal

/-- Visible to both sides (and audience protected). -/
def Visible (l : Low s) (x : z.Zg.Pt) : Prop :=
  (z.express l).Link (z.into x) (z.ferry l x) ∧ ∃ y, (z.localTube l).Link y (z.ferry l x)

theorem visible_iff (l : Low s) (x) :
    z.Visible l x ↔ (z.express l).envelope.D (z.into x) = 0 ∧
      (z.localTube l).symm.envelope.D (z.ferry l x) = 0 := by
  rw [Visible,Arena.Tube.link_iff,and_iff_left (show (z.express l).ship (z.into x) = z.ferry l x from rfl)]
  change _ ∧ (∃ y, (z.localTube l).symm.Link (z.ferry l x) y) ↔ _
  simp_rw [Arena.Tube.link_iff]; simp

end OAI.NumberTheory.RankCircuits.Archive
