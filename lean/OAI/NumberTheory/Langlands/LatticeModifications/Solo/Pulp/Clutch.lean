module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes

/-!
# Lane booking a single appointment

On any appointment that fits (e.g. viable), *all* actual-deck readings
qualify for lane authority. In the same episode we can qualify paid
photographs too.

Here: arbitrary tape (e.g. on taping warranty) at the donor and arbitrary album
(e.g. `Tape.Slot.album` at any `Hours U`); arbitrary nominal aperture
`b.W` of the album (e.g. those hours' short width). We use the fact
that having qualified as actual deck at *any* width schedule suffices
(record approval unaffected by width). Of course bare authority earned
at short width doesn't automatically give bare authority at a width
varying through the years: we're obtaining authority at *every choice*
of short width. Campaigns using varying-width authority may employ
further criteria or comparisons.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Couture Filter Author Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} (P : Pulp W)
  {I : Type} {U : UFrame I}

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {pol : P.act.Polished} {D : Vox W.bg.rates P.p C}
  {x : Tape (P.plate pol) D}

/-- The entry into the album prescribed by deck and records at the
appointment (use deck trays throughout the album). -/
abbrev clutch (b : Album x U)
    (d : Deck U) (m : (P.script.theme I).Records) : b.Snap :=
  { y := P.y, t := P.t, d := d, m := m }

variable {P} {g : Face} {d : Deck U} {m : (P.script.theme I).Records} {w : I → ℝ}

theorem ActDeck.focus (records : P.ActDeck g d m w) (p : P.Fits)
    (b : Album x U) :
    (P.clutch b d m).InFocus P.face where
  fits := p.fits
  under := records.under
  ok := records.ok
  back _ := rfl

/-- Lane entitlement on the tape. This appointment meets frame
criteria, at precisely the given actual-deck records and for the given
album (hence at *that* album's bare width, not necessarily width w). -/
theorem ActDeck.lane (records : P.ActDeck g d m w) (p : P.Fits)
    (b : Album x U) :
    (P.clutch b d m).Lane g where
  focus := ⟨_, records.focus p b, records.toOnDeck.sub⟩
  covers := records.covers
  nonempty := records.ne

theorem ActDeck.payPhoto (p : P.Fits)
    (b : Album x U)
    (z : (P.clutch b d m).Photo)
    (records : P.ActDeck z.g d m w)
    (border : Legend.Patch P.l) (active : z.stage.Active border P.t z.j) :
    z.Admitted border where
  focus := (records.lane p b).focus
  covers := records.covers
  active := active

/-- In particular: the record qualifies for bare frame authority
(frame regime hypotheses such as CI understood) at every width.
This applies notably pointwise at `v = w i` when `1 ≤ w i`: authority
at that **fixed width** through the years of those records, not here
any diagonal assertion. -/
theorem ActDeck.appointment [U.CI] (records : P.ActDeck g d m w)
    (p : P.Fits)
    (s : x.Slot (W.fleet P.p)) (v : ℝ) (high : 1 ≤ v) :
    ∃ b : Album x U, b.H = W.fleet P.p ∧ b.Range ∧
      (P.clutch b d m).Lane g ∧ b.W = v ∧
      P.ActDeck g d m (fun _ => v) :=
  ⟨s.album (Hours.byCI U v high), rfl, s.range _, records.lane p _, rfl,
   { records with wide := .of_forall (fun _ => high) }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
