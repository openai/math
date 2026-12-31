module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Policy.Signed.Booster
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.RepriceKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.RoundTrip

/-!
# Preview via nearby rational velocities

We can get a Bolster for each such velocity. We vary the layout (the old one
might no longer be suitable), but keep the threshold: it still works for
our shelf construction thanks to the `room` hypothesis (`Clear` persists).
In fact we can use the *same* Books — literally, their three data fields
carry over unchanged. This is just what `RepriceKit.squeeze` needs.
The downstream `Blueprint` uses this argument in the non-rational case
(if the other hypotheses permit); in the rational case we use Bolster directly.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate _root_.Filter Sleeve
open scoped Flume

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

section

variable {P : Site l y} {H : Head P}
  {q : Policy H} (w : S.clock.Panel → ℝ)
  {L : Layout (P.drive w)}

lemma Policy.Signed.drive (s : q.Signed) (ok : Shelf L q.j q.τ) :
    (q.drive w L).Signed :=
  ⟨ok,s.pos,s.wider,s.relay,s.aligned,s.ready,s.mist,s.spectrum⟩

lemma Series.drive {e : ℕ → Book H} {W} (s : Series e q W)
    (ok : Shelf L q.j q.τ) :
    Series (fun i => (e i).drive w) (q.drive w L) W :=
  ⟨s.null, fun i =>
    ⟨s.signed.drive w ok,(s.posted i).spends,(s.posted i).run,(s.posted i).buffer⟩⟩

end

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {f : o.Shop}
  {m : Actual B p} {H₀ : Fleet B.rates p} {h : m.Warranty f l H₀}
  {I : Type} {U : UFrame I} {b : Album h.tape U}
  {D : Daylight S}
  {J : UFrame ℕ}
  {r : Bool → KH.Ribbon m.outpost S}
  [Flume] [Imprimatur] [RepriceKit]

lemma Policy.Signed.preview
    {a : Persona b y} {B' : BoxOffice.Board}
    {H : Head a.site} {q : Policy H}
    (glory : Glory) (du : Ducat)
    (headwaters : B'.g.Headwaters)
    (L : Fort.Fortified D B'.c h) (eq : b.H = H₀)
    (tour : a.Touring B')
    (s : q.Signed)
    (en : H.Enough B'.c B'.g.min)
    (usable : H.D.A.Usable)
    (flare : q.Aglow)
    (stock : q.Stock D B'.c r)
    (tail : J.f ≤ atTop)
    {e} (ss : Series e q b.W)
    (room : ∃ g : ℝ, a.site.Clear g ∧ g * q.j ≤ q.τ) :
    Sleeve.Preview ((q.slate a.cab (badges a.year r)).plan
      (Quest.recipe a.cab a.curtain q.j)) J := by
  obtain ⟨_,hc,hc'⟩ := room
  refine RepriceKit.squeeze s.shelf.pos hc hc' (tour.goodCab s.shelf.good) e ?_
  filter_upwards [s.shelf.good.drive_rat,hc.drive] with w good_w clear_w
  intro rat _
  obtain ⟨L',ok⟩ := Cambist.shelf (good_w rat) s.shelf.pos clear_w hc'
  refine ⟨L',?_⟩
  exact (s.drive w ok).bolster (a := a.drive w) (r := r)
    glory du headwaters L eq rat (tour w (good_w rat))
    (en.drive w) usable flare stock tail (ss.drive w ok)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
