module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Airwaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Postage
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ParAvion
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Green.Foredeck
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Supper
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.BrokerDispatch

/-!
# Green beacon calls itself
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable {W : Atrium S} {I : Type}

theorem Atrium.Green.mailX [Serre.Available.{0}] [W.Funded] (waves : Airwaves W.Green)
    {o : Beacon W.bg I} {l : S.Scope o.p}
    (g : W.Green o l) [W.Physical]
    (sup : (W.fleet o.p).Supper (FieldSetup.Scope.Quake.InSeason (l := l))) :
    o.MailX l := by
  obtain ⟨K,h⟩ := W.sponsor 0
  have call (i : I) : RollCall (o.out i) l o.tuner K := by
    have rank := waves.ranks g i
    cases g with
    | mk p e _ l =>
      intro _ _ _ _ _
      exact RollCall.of_sponsor h (active.mk p (e i)) rank
  intro _ _ _ _ _ _ _ _ _ _
  refine Beacon.dispatch waves g (fun i => by intro _ _ _ _ _; exact call i) (fun s => ?_)
  refine (waves.sub g s).festival ?_ (waves.ranks g)
  intro D w
  have unary : D.hull.slots.card = 1 := by rw [w.hull,Finset.card_singleton]
  have e : D.hull.face.slots = D.hull.slots := Finset.image_image ..
  have has := g.has
  cases g with
  | mk p b _ l =>
    obtain ⟨_,_,paid⟩ := sup w.valid (fun j h => w.fit.inSeason j (e.symm ▸ h)) has
    rw [w.wage] at paid
    exact paid unary

omit [HaveSun] [Wires.ExtensionKit] in
theorem Point.Beacon.MailX.mail [Serre.Available.{0}]
    {B : Backdrop} {o : Beacon B I} {l : S.Scope o.p}
    (h : o.MailX l) (D : Daylight S) : o.Mail l D := by
  intro y U T t z A j f a u m anchor norm uok η pos
  obtain ⟨b,fast,even⟩ := norm
  have mild : (b.exp : ℝ) < 1 := by exact_mod_cast m.mild b fast.1
  obtain ⟨X,h⟩ := h anchor m.ordinary m.slots m.native m.firstLight Jet.Mint.literal
    ⟨m.flight,fast,mild,
      fun i d n => congrArg Supply.zoomMicro (even i d n), b.bronze⟩ u uok.1 η pos
  exact ⟨X,h.sub,h.slots,h.flight,h.fast,h.valid,h.paid,h.sensor⟩

end OAI.NumberTheory.Langlands.LatticeModifications
