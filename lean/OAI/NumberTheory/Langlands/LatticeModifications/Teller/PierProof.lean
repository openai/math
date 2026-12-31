module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Fount
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Laying the pier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Emission Supply Wall

/-- Consequence of grid law. -/
class GridCredit : Prop where
  rich {I D ι : Type} [AddCommGroup D] [Finite ι]
      {M : Machine I} {e : Edict M D ι} {n} :
    e.GridRenew n → e.Basic → e.program.test.Good → e.program.test.Rich n

variable {I : Type} {R : Roster} {S : Wall.Shape R}

namespace Shell.Honest

variable {M : Machine I} {w : Wharf M}
    {P : Counter S w.st.F} {H : Shell w P} (h : H.Honest)

include h

lemma resourced : Forge.Resourced H.edict H.dim := by
  intro z pos
  obtain ⟨p,u⟩ := h.credit _ _ (h.ledger.openAt_of_pos pos)
  exact ⟨p,_,u.steps.le,label_rate P z,u.stocks,u.backs P _⟩

lemma factory : ∃ p, Forge.Factory p H.edict (spokes I P) := by
  choose p u using fun v : P.footing.Ray =>
    h.credit _ _ (h.healthy.open_footing _ v.property)
  exact ⟨p,fun v => (u v).stocks,fun v => (u v).backs P _⟩

variable [Forge.DialLaw]

lemma pencil : ∃ d, Nonempty (H.edict.program.test.Pencil d (compass P.ledger.heading (spokes I P))) := by
  obtain ⟨_,f⟩ := h.factory
  obtain ⟨_,g⟩ := f.wheel h.basic
  exact ⟨_, ⟨(Forge.DialLaw.calibrated g h.basic).pencil⟩⟩

end Shell.Honest

variable {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
    {P : Counter S F} {H : Shell (x.wharf m U F) P} {d}
    {b : x.Buttons} {j : ℕ → ℕ}

lemma breaks (a : x.Age U b j d F m) :
    ∃ l, Daybreak U m.kit F l :=
  ⟨_,a.decks.daybreak⟩

lemma clear [Bare.Hand] [Serre.Available.{0}] (a : x.Age U b j d F m) :
    ((x.stage U).bill F m).ClearView (x.viewer m) := by
  have w : Bare.Dock (m.station U F) (x.viewer m).lamp :=
    ⟨a.aboard,fun i => (a.lamp i).dark,fun i => (a.lamp i).factor⟩
  exact ⟨w.aboard,w.depth,w.factor,fun _ v => Bare.Hand.bounded w v.swarm,rfl⟩

variable [DayLaw] [Forge.DialLaw] [Forge.BurstLaw] [Forge.WheelLaw]
    [OpenWater] [HarborCore] [KeystoneLaw] [Upper.Theorem] [GridCredit] [SwitchgearAPI]

lemma Shell.Honest.opened [Serre.Available.{0}]
    (h : H.Honest) (a : x.Age U b j d F m) :
    H.Opened H.dim := by
  have k := h.keystone (breaks a)
  have w := h.writes.laws
  have good := Upper.Theorem.good (KeystoneLaw.kept k).flat
  have rich := GridCredit.rich (h.resourced.gridRenew h.basic) h.basic good
  have st : H.paint.bill.Stocked H.dim := by
    refine ⟨?_,h.basic,k.rise,w.verified h.aboard.pad k.basic.heading,rich⟩
    have u := a.prod.toSetup
    exact ⟨u.station,u.roles,u.regions,u.guard,u.grown,u.stamp⟩
  have sent : H.paint.bill.Sent H.office := ⟨k.fluent,w,rfl⟩
  have ext : H.paint.bill.Exterior := a.roomy.region
  refine ⟨⟨h.bond, SwitchgearAPI.sent sent ext ?_⟩, sent, ext, ⟨w.rules,h.reckons⟩, k⟩
  obtain ⟨d,⟨p⟩⟩ := h.pencil
  have v := spans_spokes (I := I) P h.healthy
  exact st.production p v.enters v.covers

theorem pierLaw [Deposit.BillingLaw] [Bare.Hand] : PierLaw where
  window h day := by
    have k := h.honest.keystone day
    exact ⟨k,h.full day,GridCredit.rich (h.honest.resourced.gridRenew k.basic) k.basic
      (Upper.Theorem.good (KeystoneLaw.kept k).flat)⟩
  opened h := h.opened
  pad h := by
    obtain ⟨_,a⟩ := h.age
    have o := h.window.honest.opened a
    exact ⟨h.dim ▸ o,h.window.full (breaks a),h.dawn (clear a) o.regular⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
