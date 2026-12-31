module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Groove

/-!
# Putting the press to work

Great latitude about when and where to produce a pair treaty,
given a beacon and an agreement: it can be any booking meeting
the high-appointment standard of the scene. In particular no
assumption that this booking itself *came* from a stationary
episode test.

We're using that Gig can carry *high/high* play along
this particular stationary expansion (through any further
years as in the beacon), together with bare and paid payload
journeys inside the resulting episode.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open ArithmeticIntersections Arith ArithmeticShtukas Choreo Supply Emission Filter
open Cuisine Primetime Stereo Solo
open Rush Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [VelocityKit.{0}]
variable [Reamp.{0}] [Serre.Available.{0}]

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

variable {P t θ j pol} {D : Daylight S}

section
variable {I : Type} {U : UFrame I} {d : Deck U}
variable {m} {r : (P.role d m).sheets}
variable {J : Type} {V : UFrame J} {w : J → ℝ} {b : U.Branch V}

private lemma reunion (g : Gig.Gala W D) (scene : P.Scene t θ j D)
    (book : P.Booked t θ j U d m r) :
    ReunionCross P t θ j pol (shade P pol) w D d r b := by
  intro host _ n ticket _ v play plug
  have patron : (P.role d m).Patron (P.booth t b) D θ j (P.fee t θ j) :=
    (scene.patron book.rank).extend b
  have claim : (P.role d m).claimHigh (P.booth t b) θ j (P.fee t θ j) r := book.claim
  have cross : Tide.Cross (host.plug patron.cred ticket) (θ.high j).Wide r v :=
    g.crossHigh host patron claim ticket (q := v) play
  exact @cross

private lemma invited (g : Gig.Delight W D) (scene : P.Scene t θ j D)
    (book : P.Booked t θ j U d m r) :
    Invited P t θ j pol (shade P pol) D d r := by
  have := g.cable
  apply via_gig scene g.toGreeter book.rank
  · have h := book.claim
    exact ⟨h.lo,h.ready,book.ci,h.active.live,h.active.switching⟩
  · intro _ _ _ _ _ _
    exact reunion g.toGala scene book

end

open Cuisine.Terminus

lemma mint [W.Installed] [W.Equipped] [Desk W] [Gusts W] [Dust.ChartKit]
    (law : Whistle) (ferry : RenewLaw) (g : Gig.Delight W D) :
    Press W D where
  returns {P a t θ j pol} scene R fixed test _ _ _ _ _ book := by
    have := g.cable
    have scala : Scala D (shadehut P pol (shade P pol)) :=
      g.scala P.strong _ P.l
    exact Invited.back scene.pos scene.vi.duty scala (invited g scene book) fixed test
  quarter {P a t θ j pol _ _} scene ag test _ _ _ _ _ book := by
    have := g.cable
    have := g.rank
    have := g.coast
    have scala : Scala D (shadehut P pol (shade P pol)) :=
      g.scala P.strong _ P.l
    exact Invited.lease scene.pos scene.vi.duty scala (invited g scene book) law ferry ag test

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
