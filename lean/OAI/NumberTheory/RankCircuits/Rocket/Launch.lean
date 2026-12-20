/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Satellite
public import OAI.NumberTheory.RankCircuits.Rocket.Radar
public import OAI.NumberTheory.RankCircuits.Rocket.Fuse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive)


open Instrument Tunnel Hearth
variable [z.Ukulele] [z.Printer] [z.Lacquer]
set_option linter.unusedSectionVars false

/-- Agreement via radar. Relate top payloads to top candidate points. -/
private def SignalMatch (p : z.Z.Pt) (x : z.Z.Pt) :=
  p.Fits gS ∧ x.Fits gS ∧ z.forward x = z.radar (z.gala p)

private lemma sm_seed : z.SignalMatch z.seed z.seed :=
  let ⟨a,e⟩ := z.stats_seed
  ⟨a,a,by rw [show z.gala z.seed = z.forward z.seed from e, radar_forward]⟩

private lemma sm_sat (f : Fuel) : ∃ x, z.SignalMatch (z.satellite f) x :=
  let ⟨x,m,e⟩ := z.lift_radar (z.gala (z.satellite f))
  ⟨x,z.satFits _,m,e⟩

variable {z}

private lemma cents {a b : topS.R} {c d : gS.R}
    (p : Tracks a c) (q : Tracks b d) (m : c ≤ d) :
    a ≤ b + 1 := by
  xrtrop

private lemma cents_motion {f g : Fuel} (sg : f.Swing g)
    {a b t : topS.R} {c d : gS.R}
    (p : Tracks a c) (q : Tracks b d) (m : c ≤ d)
    (l : b ≤ t + topS.res (f.sigma g / U^60 + U^530)) :
    a ≤ t + topS.res (f.sigma g / U^59 + U^531) := by

  have h : topS.res (f.sigma g / U^60 + U^530) + 1 ≤
      topS.res (f.sigma g / U^59 + U^531) := by
    xrtrop only [sg.sigma_bound,f.sigma_nonneg g]
  cash only [l,h,cents p q m]

private lemma quiet {f : Fuel} (ok : f.OK) {x} (sx : z.SignalMatch (z.satellite f) x)
    (b : ℝˢ) (a : Sparse b) :
    z.harp.band (topAudible b) (f.mock z.E) x ≤ 1 := by
  let y := z.gala (z.satellite f)
  have e : z.hiHarp.loss ((f.mock z.E).sparse a) y = 0 := by
    apply loss_zero
    intro i u
    refine le_antisymm ?_ ((z.hiHarp.note i).nonneg _)
    rw [z.hi_note_apply]
    have h : (z.atop (noteMat i) y).owe y 0 = 0 :=
      (z.owe_atop (z.inBudget_note i) (full_note i) y y).trans (sat_leak ok b i u)
    rw [← h]
    apply Pt.owe_mono <;> first | exact le_rfl | rtrop
  have l : z.hiHarp.band a.audible (f.mock z.E) (z.forward x) ≤ 0 := by
    rw [sx.2.2]
    exact (z.radar_loss y _).trans e.le
  simpa only [zero_add] using cents (b := 0) (forward_band sx.2.1 a _) (by rtrop) l

private lemma cheap {f : Fuel} (ok : f.OK) {x} (sx : z.SignalMatch (z.satellite f) x) :
    z.harp.FitsIgnition z.seed f x := by
  refine ⟨quiet ok sx,?_⟩
  unfold debt
  have k := z.sm_seed
  have a : x.d z.seed ^ 2 ≤ (z.satellite f).d z.seed ^ 2 + 1 := by
    refine cents ((z.forward.d sx.2.1 k.2.1).sqr z.forward.le)
      ((z.gala.d sx.1 k.1).sqr z.gala.le) ?_
    rw [sx.2.2,k.2.2]
    exact pow_le_pow_left₀ (Pt.d_nonneg ..) (z.radar_d ..) 2
  have m : topS.res (f.debit z.E + U^1600) + 1 ≤
      topS.res (f.debit z.E) + topS.res (U^1601) := by
    xrtrop only [f.debit_nominal z.E ok]
  cash only [sat_cost (z := z) ok,a,m]

variable (z)

theorem tank : z.harp.Tank z.seed := by
  intro f g sg
  obtain ⟨x,p⟩ := z.sm_sat f
  obtain ⟨y,q⟩ := z.sm_sat g
  refine ⟨x,y,cheap sg.left p, cheap sg.right q,?_,?_⟩
  · refine cents_motion sg (z.forward.d p.2.1 q.2.1) (z.gala.d p.1 q.1) ?_ (sat_d sg)
    rw [p.2.2,q.2.2]
    exact z.radar_d ..

  · intro a ha
    have t : Tracks a (gS.res a.val) := tracks (by rtrop)
    refine cents_motion sg (z.forward.tail p.2.1 q.2.1 t) (z.gala.tail p.1 q.1 t)
      ?_ (sat_tail sg a)
    rw [p.2.2,q.2.2]
    exact z.radar_tail ..

theorem liftOff (i : z.harp.Injector z.seed) (t : z.harp.Trade z.seed) :
    z.harp.LiftOff z.seed :=
  Instrument.liftOff t i z.tank

end OAI.NumberTheory.RankCircuits.Archive
