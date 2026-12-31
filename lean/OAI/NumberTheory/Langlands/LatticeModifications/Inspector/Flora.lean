module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Spires
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Prefix
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Junction
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Pouring.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Exhaust
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Canton
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Gala

/-!
# Running the unary Inspector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

/-- Currency seam, at paid payroll. -/
structure Fares (h : m.Warranty s l H) : Prop where
  cut {I : Type} {U : UFrame I} {y} {v : Vigil h.tape U y} (fleet : v.H = H) :
    v.Authorized → ∀ u, CutPrice v u
  epi (d : ℝ) (r : (m.script S).Record) (A : Tokens) :
    r.Sound → A ⊆ r.tray.kit.tokens → A.Plain →
      ((m.armor.eye (Cloud.normalize d)).eval.map (h.plate.actor.bill r A)).Epic
  mint {I : Type} {U : UFrame I} {y} {v : Vigil h.tape U y}
      (fleet : v.H = H) {o : I → Ribbon m.outpost S} {z : ℚ} :
    v.Authorized → (z = 0 → ∀ i w, o i 0 w = ⊥) → ∀ u, Issuer v u o z

variable [Serre.Available.{0}]

structure Flora (D : Daylight S) (G : Legend.Patch l) (h : m.Warranty s l H) : Prop where
  fares : Fares h
  dim : 0 < S.clock.totalDim
  warm : h.plate.Warm (B.fuel S)
  wages : ∃ dimmer, h.tape.Licenses H G dimmer
  kiosk : KioskPlus D G h
  shrine : Shrine m.outpost D G
  cuff : Manacle D h
  balm : Balm m.outpost l D
  pours : Pouring m.outpost D G
  abundant : Abundant m.outpost D G

variable {D : Daylight S} {G : Legend.Patch l}
open Theatre

variable {T : Theatre h U y}

omit [Serre.Available] in
private lemma pos_of (setup : T.SetUp) : 0 < T.W :=
  zero_lt_one.trans_le setup.wide.exists.choose_spec

abbrev Theatre.Hours {e : T.Exposure} (P : Province l) := Hues (e.vigil P)

/-- Shades on an exposure don't depend on Gallery. -/
abbrev Swatch (e : T.Exposure) :=
  Shades e.shot.lamps ((h.plate.film.years (fun _ => T.W)).lamp T.r)

omit [Serre.Available] in
lemma Theatre.Seasoned.swatch (s : T.Seasoned G) (e : T.Exposure) :
    ∃ u : Swatch e, ∀ᶠ i in U.f, (u i).Sound := by
  obtain ⟨_, payroll⟩ := s.payroll e
  choose u su using payroll.ground.shade
  exact ⟨u,.of_forall su⟩

namespace Flora

variable [SprintKit] (κ : Flora D G h)
include κ

lemma seasoned (setup : T.SetUp) : T.Seasoned G := by
  obtain ⟨dim,lic⟩ := κ.wages
  refine ⟨setup, ?_, fun e => ⟨dim, lic.wages e.booked⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e,f,u⟩ := setup.stay.shooting (pos_of setup)
    exact ⟨e,f,u,(lic.wages u).ground.lit⟩
  · intro e i
    refine ⟨?_,setup.final⟩
    obtain ⟨t,et,c⟩ := setup.final.singleton.limit (U := e.shot.year i) (T := T.venue)
      (.of_forall fun _ => Set.mem_singleton _)
    rw [Set.mem_singleton_iff.mp et] at c
    exact c

  · intro x A n mark
    exact ((setup.stay.tier mark).load.receipts setup.stay.valid).mono fun _ p => p.fixed
  · intro x A n mark
    exact ((setup.stay.tier mark).load.receipts setup.stay.valid).mono fun _ p => p.slots mark.white
  · intro x A n mark
    have tn := setup.stay.tier mark
    refine ⟨tn, (setup.stay.word_marker (A := A)).and ?_⟩
    exact setup.stay.unit κ.warm κ.dim rfl tn

end Flora

omit [Serre.Available] in
private lemma rolled (setup : T.SetUp) {e : T.Exposure} {P : Province l}
    (auth : (e.vigil P).Authorized) {x A n} (mark : OrdMark T.sta x A n) :
    ∀ᶠ i in U.f, Rolled (e.vigil P) i (A i) (n i) := by
  let v := e.vigil P
  have bound : v.Bounded 0 0 := ⟨le_rfl,le_rfl,fun _ => le_rfl⟩
  obtain ⟨c,ready⟩ := auth.exists_ready bound
  have back : ∀ᶠ i in U.f, ∃ j, v.Backed j i 0 :=
    e.shot.epoch.eventually_iff.mpr ((auth.rolls bound ready).mono fun j p =>
      p.2.mono fun _ data => ⟨j,data.1⟩)
  have tn := setup.stay.tier mark
  filter_upwards [auth.seen _ _ _ mark, back, mark.plain, mark.allowed.valid,
    setup.stay.valid_letters tn.load mark.white,
    setup.stay.word_marker (A := A), setup.stay.sound, setup.stay.tray]
    with i seen back plain sub ne w sound tray
  obtain ⟨j,b⟩ := back
  refine ⟨seen.1, seen.2, ?_, ⟨j,0,b⟩, plain, sub, ?_, sound, ?_⟩
  · exact le_trans (zero_add _).ge b.wide
  · exact Finset.Nonempty.mono w.ge ne
  · exact tray.trans (e.booked.back _).symm

namespace Flora
variable (κ : Flora D G h)
include κ

/-- From vertical criterion to physical semantics.
This is kept for joint use. -/
theorem matures (setup : T.SetUp) {e : T.Exposure} {P : Province l}
    (auth : (e.vigil P).Authorized)
    {o : Ribbon m.outpost S} {z x} (hs : Shown h U T.f T.r x (fun _ => o) z)
    {c : ℕ+ → (e.vigil P).Copy}
    (slots : T.f.slots = {T.j})
    {r} (rises : Rises e P r c)
    (bona : let v := e.vigil P
       ∀ n, ∀ᶠ i in U.f, ∀ A, v.Seen i A →
         c n (v.year i) A.pay i ≤ native v.k A.pay i)
    {u : Swatch e} (su : ∀ᶠ i in U.f, (u i).Sound)
    (lim : Limit T.sta u (full _) (fun n => (e.vigil P).raw (c n)) x
      (plateAt h T.r T.W (fun _ => o) z))
    {d} (pos : 0 < d) (le : d ≤ T.W) :
    T.Matures o z x pos le (fun n => vacancy (e.vigil P) d (c n)) := by
  have cost := κ.fares.cut (v := e.vigil P) rfl auth u

  have mint := κ.fares.mint (v := e.vigil P) rfl auth hs.1 u
  have ap : Approaches T.r U T.f x _ _ :=
    prefix_limit cost mint su hs
      (fun _ _ mark j => ((rolled setup auth mark).and (bona j)).mono fun i ⟨r,b⟩ => ⟨r,b _ r.seen⟩)
      lim ((wn_eq pos).le.trans le)
  have good := ap.attests (κ.cuff.cuff setup) hs
  refine ⟨fun le => (rises.1 _).under setup slots auth (rises.1 _)
    (fun A sl => rises.2 A sl le) x d, ap,good,?_⟩
  have epi : ∀ A n, OrdMark T.sta x A n →
      ∀ᶠ i in U.f, ((m.armor.eye (Cloud.normalize d)).eval.map
        (h.plate.actor.bill (T.r i) (A i))).Epic := by
    intro A n mark
    exact (rolled setup auth mark).mono fun _ r =>
      κ.fares.epi _ _ _ r.sound r.sub r.plain
  intro k a
  have sl : plateS h T.r T.W (T.W-d) (fun _ => o) z =
      expand h T.r pos le (plateAt h T.r d (fun _ => o) z) := by
    funext i A
    exact plateS_wind _ _ _ _ pos le i A
  rw [sl]
  exact ⟨a.pin pos le good epi,good.pin pos le a epi⟩

variable [SprintKit] [WagesLaw]
    {g : Rise l Unit} {a : District g} {K : Set S.clock.Color} {o : Ribbon m.outpost S}
    (setup : T.SetUp)
    (cam : Campaign a D G T.d T.venue T.F' T.f T.j K)
    (paid : a.Paid T.d T.venue T.f T.j K (fun _ => o))
include setup cam

lemma agrees (e : T.Exposure) (s : Show G a) : Agrees e s := by
  have season := κ.seasoned setup
  let v := e.showV s
  have site : G.OpenAt v.G T.t.venue :=
    s.shows.openAt _ _ cam.host.pins.exists.choose_spec
  have pal : e.shot.Paletted G T.F' T.f v.G T.t :=
    ⟨setup.stay.nonempty, cam.sub, cam.host.slots.symm,
      .of_forall fun i => ⟨_,season.weather e i,site,rfl⟩⟩
  have paint : v.Painted :=
    let ⟨_,pay⟩ := season.payroll e
    ⟨_,_,_,pay,pal⟩
  have auth := WagesLaw.authorized paint
  refine ⟨site,pal,auth,?_,?_,?_⟩
  · intro z hz n
    have b := s.shows.pays cam.host.belt n
    have z0 := (Rat.cast_nonneg (K := ℝ)).mpr hz
    have gv : s.P.O.Valid (s.gal.fee n) := ⟨b.mem,fun _ i => (b.bounds i).1⟩
    exact gv.smul z0
  · intro z hz n
    have b := s.shows.pays cam.host.belt n
    have z0 := (Rat.cast_nonneg (K := ℝ)).mpr hz
    exact ⟨_,mul_nonneg z0 b.pos.le,
      fun i => mul_nonneg z0 (b.bounds i).1,

      fun i => mul_le_mul_of_nonneg_left (b.bounds i).2 z0⟩
  · intro x A n d mark hd
    exact (rolled setup auth mark).mono fun _ r =>
      r.align ((wn_eq hd.1).le.trans hd.2)

include paid

/-- The actual limiting vertical coupons (before aperture specialization).
Retained for joint use. -/
lemma limit {q z x} (small : q ∈ Set.Ioo 0 (a.rate K))
    (live : XP.Live T.f q x z) {e : T.Exposure} (s : Theatre.Script e G a z)
    {u : Swatch e} (su : ∀ᶠ i in U.f, (u i).Sound) :
    Limit T.sta u (full _) (fun n => s.vigil.raw (s.pages n)) x
      (plateAt h T.r T.W (fun _ => o) z) := by
  have geo := limit_gallery (q := e.shot)
    κ.kiosk κ.shrine cam paid s.shows e.booked setup su e.lit small live (full _)
  rw [push_full] at geo
  have agree := κ.agrees setup cam e s.toShow
  exact geo.redo
    (fun n => (agree.pay.hi (s.bound n) (s.ready n) x).1)
    (fun n => (agree.pay.hi (s.bound n) (s.ready n) x).2)

theorem spring : T.Spring G a (a.rate K) o := by
  have season := κ.seasoned setup
  obtain ⟨P,c,showing⟩ := cam.sound.hasVenue
  have sh : ∀ {q z x}, q ∈ Set.Ioo 0 (a.rate K) → XP.Live T.f q x z →
      Shown h U T.f T.r x (fun _ => o) z := by
    intro q z x small live
    obtain ⟨holds,fief⟩ := κ.shrine.redeem cam paid showing
    have vest : Vested D G T.d T.venue T.F' T.f q (a.site c 1) (fun _ => o) :=
      ⟨small.1,_,_,holds,small.2,fief 1⟩
    exact κ.cuff.shown setup vest live
  refine ⟨season, cam.sound.pos K, cam.host.pins.exists.choose_spec,
    gala cam paid κ.balm κ.abundant κ.pours,
    ⟨P,c,showing⟩, κ.agrees setup cam, sh, ?_⟩
  intro q z x small live e s d p le
  have auth := (κ.agrees setup cam e s.toShow).pay
  obtain ⟨u,su⟩ := season.swatch e
  obtain ⟨_,_,_,cut⟩ := cam.sound.hasMint
  refine κ.matures setup auth (sh small live) cam.host.slots
    (s.rises cam.host.pins.exists.choose_spec cut live.nonneg) ?_ su
    (κ.limit setup cam paid small live s su) p le
  intro _ n
  exact (s.ready n).mono fun i r _ seen => (r _ seen.enrolled).inside i

omit setup cam paid in
theorem vernal : Vernal D G h :=
  ⟨κ.spring⟩

end Flora

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
