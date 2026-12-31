module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Decor
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantPawn
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-!
# Clearance to grants

Use stocked magazines to supply pawnability for all prices.
The required photo bounty and gadget validity follow from
page printing and Life (using horizontal brilliance).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open _root_.Filter Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author Filigree Moray

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] {B : Backdrop} {m : Actual B p}
variable [QLinear B.N] {o : Foundry B S} {s : o.Shop}
  {H : Fleet B.rates p}
  {h : m.Warranty s l H} {D : Daylight S} {c : Census}
  {I : Type} {U : UFrame I} {b : Album h.tape U}
  {x : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}

variable [Bunker.EstateAPI l.ground]

namespace Magazine

variable {M : Magazine g} {op : KH.Ribbon m.outpost S}
  {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}
  {A a : ℚ}
  (st : M.Stocked D c x.t G z op A)
  (placed : Positioned g x z G j sh)

include st placed

lemma Stocked.admitted : (M.photo x z G j).Admitted (c.emblem l) where
  focus :=
    let ⟨f,hf⟩ := placed.focus
    ⟨f,hf,hf.under.covered placed.covers⟩
  covers := placed.covers
  active := (M.k.worthy st.accept st.fits).active_plain (placed.ordinary ())
    placed.slots placed.fits.legal placed.venue

variable [Palm.Law] [XP.Service] [PrintLaw]

lemma Stocked.grant
    (L : Fortified D c h) (eq : b.H = H)
    (e : b.Enlisted (c.emblem l)) (pos : 0 < a) (lt : a < A)
    (lit : Lit x (fun _ => op) G a) (mode mode' : Seal.Mode) :
    Palm.Grant mode ((M.photo x z G j).bounty mode)
      ((narrow b (fun _ => op)).gadget U G a x.m mode')
      (tariff S.clock.totalDim) (M.fares G z x.t) := by
  have := placed.ci
  have p := (e.page (st.admitted placed)).pays mode
  have v := (L.backed eq placed lit).1.valid mode mode'
  have lg : S.clock.totalDim = G.light (fun _ => S.clock.totalDim) := by
    simp [Face.light, placed.slots]
  rw [lg]
  refine Palm.CanPawn.grant (adm := M.fares G z x.t) (D := (M.photo x z G j).deposit)
    (b := b.run.buttons) ?_ p v
  intro X val hx
  exact st.canPawn L eq placed pos lt X val (fun n => (hx n).2)

end Magazine

variable [Palm.Law] [XP.Service] [PrintLaw]

theorem decorate (L : Licensed D c h) (F : Fortified D c h) (r) :
    Decorated D r c h where
  grant {I U b} eq range ci {x G f} focus cover {g P K j v op} clear fuel {d k z} cut ok az {a} ha := by
    have box : h.tape.Mailbox b.H (c.emblem l) := by rw [eq]; exact L.box
    have e := box.enlisted range
    choose sh shade using e.ground.shade
    have placed : Positioned g x (beta g) G j sh :=
      ⟨ci, range, ⟨_,focus⟩, cover, clear.slots, clear.pins, clear.valid.ordinary, .of_forall shade⟩
    obtain ⟨A,lt,hi⟩ := exists_between ha.2
    have w : Watch h x.t G f x.d x.m (fun _ => b.W) :=
      ⟨⟨focus.under.covered cover, focus.fits, focus.under, cover⟩,
       .of_forall fun _ => range.ge, focus.ok⟩
    exact (stocked clear fuel cut ok az hi).grant placed F eq e ha.1 lt
      (clear.brilliance ⟨fuel, L.kiosk.toKiosk⟩ w ha).lit

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
