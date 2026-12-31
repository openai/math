module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Position
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Assembly

/-!
# Fort on the actual kiosk

Input bills and thresholds. We want one clean
activation interface, with the loans discharged behind it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall Supply Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

def Region (g : Rise l Unit) {y} (t : Terrain l y) (G : Face) (A : ℚ) (κ : ℝ) : Prop :=
  ∀ i ∈ G, ∀ v ∈ Set.Icc 0 (A : ℝ),
    g.Region κ (S.clock.ink (t.sched.side i) (t.sched.color i)) v

/-- One sale. Price the unit wage of the shot. Allow any seal, multiple,
and lot if we can fund (vest at the aperture) the corresponding coupon. -/
def Sale {y} (t : Terrain l y) (G : Face) (z : g.Tags) (A : ℚ) (c : Census)
    (s : Shot g) (W : ℝ) (ε : ℚ)
    (admitted : KH.Site s.k.province → Prop) : Prop :=
  c.accept s.k ∧ s.D.Fits z ∧
  ∃ (m : Brocade (g.shape g.base)) (γ : m.Seal s.D.A.D) (N : ℕ+), ∃ U site,
    Region g t G A m.aperture ∧ m.Trade s.D.A γ N ∧
    m.Prices γ N U s.X s.cost ∧ admitted site ∧
    site.e = s.k.coupon m γ N U ∧ W ≤ (ε : ℝ) * site.D

structure Salvo.Converges (w : Salvo g) : Prop where
  pos : 0 < w.a
  wide : w.a < w.A
  nonneg : ∀ n, 0 ≤ w.ε n
  limit : Tendsto w.ε w.J.f (𝓝 0)

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {m : Actual B p} {H : Fleet B.rates p} {h : m.Warranty s l H}
  {I : Type} {U : UFrame I} {b : Album h.tape U}

abbrev narrow (b : Album h.tape U) (r : I → KH.Ribbon m.outpost S) :
    XP.Narrow b.run.years :=
  h.narrow (fun _ => b.W) r

variable [Serre.Available.{0}]

def Admits (D : Daylight S) (c : Census) (a : b.Snap)
    (r : I → KH.Ribbon m.outpost S) (G : Face) (A : ℚ) {R : Province l}
    (site : KH.Site R) :=
  ∀ f, a.InFocus f →
    KH.Vested D (c.emblem l) a.d (fun _ => a.t) f G A site r

/-- Supply a sequence of sales. -/
def Sales (D : Daylight S) (c : Census) (a : b.Snap)
    (r : I → KH.Ribbon m.outpost S) (G : Face) (z : g.Tags) (w : Salvo g) :=
  ∀ n, Sale a.t G z w.A c (w.shot n) b.W (w.ε n) (Admits D c a r G w.A)

def Lit (a : b.Snap) (r : I → KH.Ribbon m.outpost S) (G : Face) (A : ℚ) :=
  (narrow b r).LitUp U G A a.m S.clock.totalDim

structure Licensed (D : Daylight S) (c : Census) (h : m.Warranty s l H) : Prop where
  kiosk : KH.KioskPlus D (c.emblem l) h
  box : h.tape.Mailbox H (c.emblem l)

/-- Interface to have at this actual kiosk. -/
structure Fortified (D : Daylight S) (c : Census) (h : m.Warranty s l H) : Prop where
  serves {I : Type} {U : UFrame I} {b : Album h.tape U} {g : Rise l Unit}
    {a : b.Snap} {z G j sh} (r) :
    b.H = H → Positioned g a z G j sh →
    (∀ A, Lit a r G A →
      (narrow b r).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim) ∧
      ((narrow b r).wide sh).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim)) ∧
    (∀ w : Salvo g, w.Converges → Sales D c a r G z w →
      Lit a r G w.A ∧
      Stock (w.pawn a z G j (narrow b r) sh) b.run.buttons (fun _ => S.clock.totalDim))

namespace Fortified

variable {D : Daylight S} {c : Census}
  {a : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}
  {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}
  {r : I → KH.Ribbon m.outpost S}
  (L : Fortified D c h)
  (eq : b.H = H) (pos : Positioned g a z G j sh)

include L eq pos

lemma backed {A} (lit : Lit a r G A) :
    (narrow b r).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim) ∧
    ((narrow b r).wide sh).Backed U G A a.m b.run.buttons (fun _ => S.clock.totalDim) :=
  (L.serves _ eq pos).1 _ lit

variable {w : Salvo g} (conv : w.Converges) (sales : Sales D c a r G z w)
include conv sales

lemma stock :
    Stock (w.pawn a z G j (narrow b r) sh) b.run.buttons (fun _ => S.clock.totalDim) :=
  ((L.serves _ eq pos).2 w conv sales).2

/-- Same sales, plus lighting at the narrower aperture, including on the
repeated year, for the stronger result. -/
lemma fits (ci : w.J.CI)
    (lit : Lit a r G w.a) (again : Lit (echo w.J a) (fun i => r i.2) G w.a) :
    (w.pawn a z G j (narrow b r) sh).Fits b.run.buttons (fun _ => S.clock.totalDim) := by
  have both := (L.serves _ eq pos).2 w conv sales
  have copies := L.backed (b := copies w.J b) eq (pos.copied w.J) again
  exact finish _ both.2 ci pos.shade
    (L.backed eq pos lit).1 (L.backed eq pos both.1).2 copies.1 copies.2

end Fortified
end OAI.NumberTheory.Langlands.LatticeModifications.Fort
