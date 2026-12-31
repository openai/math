module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Armor
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Aim
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Badge

/-!
# Fortifying the kiosk
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {m : Actual B p} {H : Fleet B.rates p} {h : m.Warranty s l H}
  {I : Type} {U : UFrame I} {b : Album h.tape U}

variable {a : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}
    {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}

private lemma held (p : Positioned g a z G j sh) {f} (hf : a.InFocus f) :
    KH.Held (o := m.outpost) h.plate a.d (fun _ => a.t) a.t f G a.m (fun _ => b.W) where
  wide := .of_forall fun _ => p.range.ge
  fits := .of_forall fun _ => hf.fits
  final := hf.fits
  climate := hf.fits.legal.climate (.of_forall fun _ => rfl)
  winter := (hf.clear p.range).booked.winter
  under := hf.under
  covers := p.covers
  ok := hf.ok
  sub := hf.under.covered p.covers
  unary := ⟨_, p.slots⟩

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}

private lemma mailbox (L : Licensed D c h) (eq : b.H = H) :
    h.tape.Mailbox b.H (c.emblem l) :=
  Eq.mp (congrArg (fun H' => h.tape.Mailbox H' (c.emblem l)) eq.symm) L.box

variable {r : I → KH.Ribbon m.outpost S}

private lemma backed [PIT.ShadeTools] (peel : XP.Peeling)
    (L : Licensed D c h) (eq : b.H = H)
    (pos : Positioned g a z G j sh)
    (A) (lit : Lit a r G A) :
    (narrow b r).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim) ∧
    ((narrow b r).wide sh).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim) := by
  obtain ⟨f,hf⟩ := pos.focus
  have e := (mailbox L eq).enlisted pos.range
  have lit' : (narrow b r).LitUp U G A a.m (G.light (fun _ => S.clock.totalDim)) := by
    rw [Face.light, pos.slots, Finset.sum_singleton]
    exact lit
  have hh := armor peel e.ground (r := fun i => h.treasury (r i))
    (.of_forall fun _ => Backdrop.Opals.sound ..) pos.shade (e.age hf pos.ne pos.covers) lit'
  exact ⟨⟨_, hh.1⟩, ⟨_, hh.2⟩⟩

variable [Wall.Bunker.EstateAPI l.ground] [Custodian.Period.TillKit]

private lemma round (L : Licensed D c h) (eq : b.H = H)
    (pos : Positioned g a z G j sh)
    {w : Salvo g} (sales : Sales D c a r G z w) (n) :
    let P := w.pawn a z G j (narrow b r) sh
    Lit a r G w.A ∧
    (P.D n).Fits b.run.buttons (fun _ => S.clock.totalDim) ∧
    XP.AimsAt G w.A (P.ρ n) (P.Q n).ledger.heading ∧
    KH.Lock (a.m.station U G) (P.υ n) P.k w.A (w.ε n) := by
  intro P
  let s := w.shot n
  obtain ⟨f,hf⟩ := pos.focus
  have t := held pos hf
  obtain ⟨acc,fit,_,_,_,_,site,region,trade,price,adm,coupon,reserve⟩ := sales n
  have vest := adm _ hf
  refine ⟨((L.kiosk.tranche t).brill vest).lit, pos.fit_deposit acc fit (mailbox L eq),
    s.aim z G a.t region pos.ne trade price, ?_⟩
  refine L.kiosk.lock (q := a.shooting) (u := sh) (lit := b.lit) (v := P.υ n)
    (hf.clear pos.range).booked t pos.slots vest pos.shade ?_ reserve
  let sails := fun H' => KH.Sails
    (a.shooting.period H' G (s.k.province.legend _ j) a.t b.lit) site.e (P.υ n)
  apply Eq.mp (congrArg sails eq)
  have ok := s.k.ordinary pos.ordinary s.X
  exact s.plates a z G j (coupon.trans (s.k.coupon_eq trade ok price))

lemma serve [Bakery.Kit] [PIT.ShadeTools] (peel : XP.Peeling) (L : Licensed D c h) :
    Fortified D c h where
  serves r eq pos := by
    refine ⟨backed peel L eq pos, ?_⟩
    intro w conv sales
    have rounds := round L eq pos sales
    have lit := (rounds 0).1
    exact ⟨lit, assemble _ conv.pos conv.wide pos.ne conv.limit conv.nonneg pos.shade lit
      (fun n => (rounds n).2.1) (fun n => (rounds n).2.2.1)
      (fun n => (rounds n).2.2.2.interlock) (fun n _ _ => (rounds n).2.2.2.low)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
