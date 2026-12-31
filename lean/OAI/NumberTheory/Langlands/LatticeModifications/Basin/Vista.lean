module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Endpoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Insurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Outlook
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Lanyard
import OAI.NumberTheory.Langlands.LatticeModifications.Place
import OAI.NumberTheory.Langlands.LatticeModifications.Heights

/-!
# From the lookout

One lookout, the same for all the short palettes. We can use Daisle
through the roster. Moreover, for pairs of entries at such a palette,
we can call for a Storm across *those* entries (including the condition from Insurance on
other palettes, short just for those two).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Basin

set_option autoImplicit false

open ArithmeticIntersections Arith Supply FundamentalCurve Billet Dusk Twilight WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]

private theorem hydra_of_globe {B : Backdrop} {W : WireSys B.N} {I : Type}
    {x : I → Legation.Row S W} {f : Face} (g : Legation.Globe x f) : Legation.Hydra x f := by
  obtain ⟨_, g⟩ := g
  intro _ U A r rate
  obtain ⟨m, pass⟩ := (g U).1.rich A r rate
  exact ⟨m, fun d => (g U).2 d A r rate _ pass⟩

variable [HaveSun] [Wires.ExtensionKit.{0,0}] [Reamp.{0}] [Serre.Available.{0}]
    [RankQuotients.{0}]
    {W : Palace S} {T : Tower W.B} [T.ProductLaws] {D : Daylight S}
    {I : Type} [Nonempty I]

private noncomputable abbrev pier (L : Lineup W I) (i : I) : Pier S L.seat.sys where
  o := (L.donor i).out
  l := (L.donor i).l
  turn := L.turn i

private theorem endpoint_of_lookout (L : Lineup W I) (J)
    (ready : [Finite I] → L.Ready)
    (hot : Hot L J)
    (good : ∀ i, W.good (L.donor i).out (L.donor i).l)
    (look : ∃ b : Lookout (pier L), b.Ok)
    (daisle : Daisle S W.bg W.good)
    (insurance : Storm.Insurance W D)
    (beacon : ∀ {m} (e : Exhibit L m), e.Coastal →
      ∀ h X, (∀ i, (L.style J).Short (L.donor i).p h X) → e.Bright h X) :
    Endpoint L J D := by
  let s := L.style J
  obtain ⟨b, ok⟩ := look
  have globe (h X) (short : ∀ i, s.Short (L.donor i).p h X) :
      Legation.Globe (L.pack h X).row h := by
    have q := daisle.globe (ok.morning id hot short) good
    exact q

  refine ⟨ready, hot, ?_⟩
  intro h X ne short
  refine {
    trip := L.trip_of_hydrated J (fun f x _ q => hydra_of_globe (globe f x q)) ne short
    bright := fun e _ c => beacon e c h X short
    bolt := ?_
    globe := globe h X short
    knot := L.knot_of_globe J hot h X ne short (globe h X short)
  }
  intro k c d hc hd
  apply insurance.bolt (c := k.counter) (b.view s) X
    c.rider d.rider (b.slip c.d) (b.slip d.d)
    (hot c.d) (hot d.d) (ok.repeats s) _
    (short c.d) (short d.d) hc.cradle hd.cradle hc.scene hd.scene
  intro f y sc sd
  obtain ⟨lobby, hits⟩ := ok.sees s f y
  exact ⟨lobby, hits _ (hot c.d) sc, hits _ (hot d.d) sd⟩

theorem Table.endpoint (z : Table W T I)
    (s : Style S) (ready : ∀ i, s.Ready (z.entry i).l)
    (le : z.level.H ≤ (gal W T).H)
    (out : z.watch.Outlook) (daisle : Daisle S W.bg W.good)
    (insurance : Storm.Insurance W D)
    (beacon : ∀ {m} (e : Exhibit (z.walk s ready) m), e.Coastal →
      ∀ h X, (∀ i, s.Short (z.donor i).p h X) → e.Bright h X) :
    Endpoint (z.walk s ready) s.J D := by
  let L := z.walk s ready
  refine endpoint_of_lookout L s.J (fun [_] => z.ready s ready) ready
    (fun i => (z.entry i).good) ?_ daisle insurance beacon
  have := out.heights le z.entry
  exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Basin
