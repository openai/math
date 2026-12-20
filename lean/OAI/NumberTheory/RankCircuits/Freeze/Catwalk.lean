module

public import OAI.NumberTheory.RankCircuits.Freeze.Remit
public import OAI.NumberTheory.RankCircuits.Bard.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

theorem Fair.temper {E : EC.Env} {g : Pilot E} (h : Fair E g) (k : ℕˢ)
    {z : Scale} (b : QS 600 ≤ z) : Mild z (Freeze.hoist E k g) := by
  constructor
  · trop only [h.low k,b]
  · rw [← hoist_inv]; trop only [h.inv.low k,b]

theorem small_shear (l : Low s) {u : ℝˢ} (h : NS u) :
    SmallStep s (shearAmount s.a u) := by
  unfold shearAmount
  have g (r : ℝˢ) : (hfloor r : ℝˢ) ≤ r ∧ r < (hfloor r : ℝˢ) + 1 := by
    standardize; exact ⟨Int.floor_le r, Int.lt_floor_add_one r⟩
  trop [h.bounded, g (u * (shearBase * hsqrt s.a))]

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false

namespace Cruise
variable (R : Cruise z) (l : Low s) {a : Bay}

/-- Insert after angular crossing. -/
abbrev reached (x : Pano3 z) (m : Move) :=
  R.C.insert s (R.look l x m)

/-- Insert at canonical unsheared sail (right side of diagram). -/
abbrev fore (p : Pano z) := R.C.inlaid l (R.bow p)

theorem look_ex (x : Pano3 z) (m : Move) :
    R.look l x m =
    z.lunge s R.C.duet (shearAmount s.a x.theta)
      (z.poolMotion s m (z.onto l (R.pair x.panel))) := by
  unfold look Archive.look
  rw [z.thrust_remote]
  exact congrArg (· (z.onto l (R.pair x.panel))) (z.lunge_motion l ..).eq.symm

theorem look_zero (p : Pano z) (m : Move) :
    R.look l (p.chamber 0) m =
      z.poolMotion s m (z.onto l (R.pair p)) := by
  unfold look Archive.look
  rw [HPanel.theta_chamber,HPanel.panel_chamber,z.thrust_zero l]
  rfl

namespace Valid
variable {R} (v : R.Valid a) {p : Pano z}
include v

theorem exposed (n : NS p) : z.Exposed l (R.pair p) :=
  (v.node n).exposed l

theorem exposed_bow (n : NS p) : z.Exposed l (R.bow p) :=
  Archive.exposed_motion l (v.exposed l n) _

theorem reached_zero (n : NS p) :
    R.reached l (p.chamber 0) (R.tack p) = R.fore l p := by
  unfold reached fore Course.inlaid bow Archive.motion
  rw [R.look_zero,(v.exposed l n).onto_perm]

theorem sides (n : NS p) :
    z.StageRow R.C.row (R.t+p.a) (R.pair p) ∧
    z.StageRow R.C.tail (R.t+p.b) (R.pair p) := by
  have f := z.harp.fired_activate_all z.seed v.ok ((centered_both R.C.duet _).mpr (v.center n))
  constructor <;>
    exact Archive.Fired.stageRow f (by simp [both,Course.row, Course.tail,clocks_a,clocks_b])

theorem clock : |R.t| ≤ clockCap := by trop only [v.time]

theorem crossing {g : Pilot z.E} (f : Fair z.E g) {x : Pano3 z} (n : NS x) :
    let m := sail z.E R.k g
    (R.reached l x m).Near (QS 1300)
      (inbound s (R.C.torch.returner (shearAmount s.a x.theta))
        (R.C.insert s (z.poolMotion s m (z.onto l (R.pair x.panel))))) := by
  have e {u : ℝˢ} (h : NS u) : hexp u ≼ 1 := by
    simpa only [show hmap Real.exp u = hexp u by standardize; rfl]
      using (h.map Real.continuous_exp).bounded
  dsimp only [reached]; rw [R.look_ex]
  exact Course.float (v.exposed l n.ch_panel) v.ready v.clock
    (e n.ch_panel.pan_a) (e n.ch_panel.pan_b) (v.sides n.ch_panel).1 (v.sides n.ch_panel).2
    (hoist_det ..) (f.temper _ (by trop only)) (small_shear l n.ch_theta)

theorem ahead (n : NS p) {θ} (h : NS θ) :
    (R.reached l (p.chamber θ) (R.tack p)).Near (QS 1300)
      (inbound s (R.C.torch.returner (shearAmount s.a θ)) (R.fore l p)) := by
  rw [← v.reached_zero l n]
  have t := v.crossing l (scout_fair z.E n.pan_c) (n.pan_chamber h)
  rw [HPanel.panel_chamber,HPanel.theta_chamber] at t
  unfold reached; rw [R.look_zero]
  exact t

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Valid
