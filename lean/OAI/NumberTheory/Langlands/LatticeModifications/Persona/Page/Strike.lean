module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page.Sept
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hoist
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Anneal
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coal
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Full

/-! Heating at a positive aperture -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page

open Supply PIT Cuisine Quest Iris Lander Author Clearance Stamen
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    {I : Type} {U : UFrame I} {b : Album x U}
    {a : Persona b y} [Serre.Available.{0}]
variable {d : Dealer S} {D : Domain S.clock} {o : Thermo a.twin} {bid : Bid}
  {τ : Mountain.Task (Worth.Mask S)} {δ : ℝ} {v : ℚ} (t : a.Page d D o bid τ δ v)
include t
variable (k : a.Kitchen d)


variable {h : Cache.Perch b.run.years U a.twin.fx a.twin.fy a.m} (lay : h.Valid U)

open Cache Trolley Emission.Years


variable [Hoist]

include k lay

private lemma receipt {j : h.tY.Packet} (bl : Black o τ v j)
    {z : h.seed} {i : h.tX.Packet} (q : Target o (z.grain.width+i.val.tag.width)) :
    let c := kettle o h τ
    Mor.ker (ticket c j z i τ.mask) = c.recipe.k (c.label z i j) _ τ.mask := by
  intro c
  obtain ⟨_,_,l⟩ := t.swellX k lay z i q
  obtain ⟨_,r⟩ := bl.fuel.swell
  have f := stamp k
  have rev := (k.shines τ.a).good.earns (t.rim q).1
    (k.kiln.join ((f.valid.mono fun _ p => p.1).and f.gate) l r)
  have e : c.label z i j = z.grain.width + i.val.tag.width + o.Y.width v :=
    congrArg _ ((zero_add _).trans bl.width)
  rw [← e] at rev
  exact Hoist.recovered k.ci rev τ.mask

open Sweep Probe

variable [MintLaw] [PricingAPI] [Haul.Ready] [ShadeTools] [SummerLaw]
  [Shuttle.TicketLaw] [Fanfare.DrumLaw] [Forge.DialLaw]

lemma fires (sup : a.Stocks o h τ) :
    ∃ f ∈ (o.gift h (a.grant τ) τ).T v,
      Smolders (X := o.dialX h) o.d (fun s => o.card.height s)
        (a.homes o h) (f.cash τ.mask) (a.grant τ).rate (bid.erosion o.d δ) := by
  obtain ⟨j,bl⟩ := t.black k lay
  obtain ⟨⟨vou⟩,real⟩ := sup 0 t.satellite
  have g := at_pair k lay
  obtain ⟨_,age⟩ := g.gx
  have sw := age.sweet
  obtain ⟨_,bulb,l,r,warm⟩ := t.warm k lay bl sw.watts
  have ready := t.weather.ready
  obtain ⟨pen⟩ := Beam.pencil age (ready.x.lot ready.dx)
  refine ⟨_,t.issued bl,?_⟩
  rw [Bid.erosion,mul_assoc]
  refine anneal g sw vou real (t.hotY bl) _ bulb τ.mask l r pen ready.x.slice
    (Window.full_slit k.civil U k.playing.w) ?_
  intro s u hu z tube i
  have wd : i.val.tag.width = o.X.width u :=
    ((o.tunedX ..).mp ((o.kite h (a.grant τ) τ 0).x.tuned (d := o.d) pen u)).2
  have q : Target o (z.grain.width + i.val.tag.width) :=
    ⟨s,_,u,tube,Rat.cast_le.mp hu,congrArg _ wd⟩
  rw [t.receipt k lay bl q]
  exact ⟨t.hotX z i q,warm z i q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page
