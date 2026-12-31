module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Possession
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Wheel
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust

/-!
# Eligibility from album payroll

Basic consequences used in activating the Persona era.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
open Lander Author Mandate
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
variable {a : Persona b y}

lemma Playing.range (h : a.Playing) : b.Range :=
  ⟨h.w, h.high, h.deep⟩

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {border : Legend.Patch l}

/-- Year starts in good standing. -/
structure Listed (a : Persona b y) (border : Legend.Patch l) : Prop extends a.Playing where
  ci : U.CI
  enlisted : b.Enlisted border

lemma Playing.listed (h : a.Playing) (ci : U.CI) (m : x.Mailbox b.H border) :
    a.Listed border :=
  ⟨h, ci, m.enlisted h.range⟩

lemma Listed.down (h : a.Listed border) : a.curtain.Down U :=
  a.down h.enlisted.ground

lemma Listed.focus (h : a.Listed border) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d a.site.F a.m :=
  h.age_here h.enlisted.warm

lemma Listed.ages (h : a.Listed border) (d : Bool) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d (a.site.side d) a.m := by
  cases d
  · exact h.age h.enlisted.warm ⟨_, a.site.i.property⟩ a.site.left
  · exact h.age h.enlisted.warm ⟨_, a.site.j.property⟩ a.site.right

lemma Listed.aboard_station (h : a.Listed border) :
    PIT.Aboard (a.cab.station a.site.F) a.cab.lamp :=
  h.enlisted.ground.aboard h.focus

lemma Listed.aboard (h : a.Listed border) :
    PIT.Aboard a.cab.wheel a.cab.lamp := by
  have s := h.aboard_station
  refine ⟨⟨?_, s.furnished, s.bound, s.positive⟩, s.full⟩
  refine ⟨s.stock, ?_, fun _ => id, ?_⟩
  · exact (by norm_num : (0 : ℚ) ≤ 2)
  · exact PIT.Station.refills_steps s.stock (.of_forall (fun _ _ => id)) (fun _ => id)

variable [Serre.Available.{0}] [DayLaw] [PrintLaw]

lemma Listed.signed_of_lit (h : a.Listed border) {H : Head a.site}
    (lit : H.Lit border) : a.Signed H :=
  h.toPlaying.signed h.ci h.enlisted.warm rfl lit (PrintLaw.ink h.enlisted.folio)

lemma Listed.signed [Wall.Bunker.EstateAPI l.ground]
    {c : Census} (h : a.Listed (c.emblem l))
    {H : Head a.site} (good : H.Good c) : a.Signed H :=
  h.signed_of_lit (good.lit h.good)

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
