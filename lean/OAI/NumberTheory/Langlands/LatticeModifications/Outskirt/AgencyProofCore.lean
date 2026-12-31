module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Agency
import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Through
import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Cash
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Agency proof

Apply the Through criterion to the lens from a mirror jump on a
year where the records are sound and accepted.

Using tickets, one matches the bills and identifies tinting on ambient
cuts with literal equality to the `glare` image. This gives both
directions of the calibration: (1) transporting cuts on the grade object
and pulling through the new bill is the same as pulling first
then applying glare; (2) to see that a plate entry transports
to its counterpart, write as a push along the bill.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
open ArithmeticIntersections Arith Solo Supply PIT Filter Emission
open scoped Ac
set_option autoImplicit false

private lemma honest (a : Armor) (v : a.View) : Through.Honest (a.lamp v) :=
  fun _ _ => (a.lamp_ν v _).trans ((a.lamp v).len_defect ..)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] {W : Palace S} {I : Type}

variable (P : Pulp W) (m : (P.seat.script.theme I).Records) (y : P.Suit)
local notation "Src" => Pulp.seat P
local notation "Dst" => Pulp.seat (Pulp.mirror P y)
local notation "n" => Pulp.project P m
local notation "oldYear" => Seat.years Src I
local notation "newYear" => Seat.years Dst I
local notation "μ" => Years.lamp oldYear m
local notation "ν" => Years.lamp newYear n

private abbrev paid (x : Seat W) (o : x.Opals) (z : ℚ) (w : Sigils) :=
  KH.voucher x.tailor () W.foundry w (o.gem z w)

private lemma glare_paid (o : (Src).Opals) (z : ℚ) (w : Sigils) :
    P.glare y (paid Src o z w) = paid Dst (P.gift o) z w := by
  have gem : (P.gift o).gem z w = P.turn (o.gem z w) := by
    simp only [Backdrop.Opals.gem]
    split
    · exact P.turn.app_bot.symm
    · rfl
  have dye : P.turn.op (W.foundry.dye w (o.gem z w)) = W.foundry.dye w ((P.gift o).gem z w) := by
    rw [gem]
    exact P.turn.op.app_cyl _ _
  exact (P.glare_base (y := y) _).trans (congrArg _ dye)

variable [Serre.Available.{0}] (U : UFrame I)
variable (i : I)

/-- Conditions used at an individual year. -/
private structure Frame : Prop where
  capital : KH.Capital (Src).tailor W.shop
  capital' : KH.Capital (Dst).tailor W.shop
  jumps : P.Jumps y
  accepts : ((P.jump y U).calendar.day i).accepts (m i) n
  sound : (m i).Sound
  sound' : (n i).Sound

namespace Frame

variable {P m y U i} (h : Frame P m y U i)

private abbrev foot :=
  ((P.jump y U).calendar.day i).foot _ _ h.accepts

/-- Cast the lens with lamp-facing types. -/
private abbrev lens :
    Lens (μ i).eye ((UFrame.Branch.id U).over i) (fun j => (ν j).eye) :=
  h.foot.lens

private abbrev grade :
    h.lens.Grade (((oldYear).machine m).R i) ((newYear).machine n).R :=
  h.foot.grade

private abbrev tint :=
  Through.Tint (p := μ) (q := ν) h.grade

private abbrev payment :=
  Through.Payment (p := μ) (q := ν) h.grade

include h in
private lemma baked :
    W.hall.Baked (Src).dress ((UFrame.Branch.id U).over i)
      (fun _ => W.hall.look y) (P.ray I) :=
  eventually_pure.mp (h.jumps.done ⟨pure i⟩)

private lemma ticket :
    (W.hall.tour (Src).dress ((UFrame.Branch.id U).over i)
      (fun _ => W.hall.look y) (P.ray I)).Ticket h.foot :=
  h.baked.printed.ticket _ _ h.accepts

variable {A : Tokens} (ha : A ⊆ (m i).tray.kit.tokens) (pa : A.Plain)

private abbrev readback (j : I) (A : Tokens) :=
  ((Dst).actor.eye ()).eval.map ((Dst).actor.billAt (n j) (m i).tray A)

section
variable (P m y i)
omit [Serre.Available] in
private lemma readback_eq (A : Tokens) :
    readback (P := P) (m := m) (y := y) (i := i) i A =
      KH.changeBill (Dst).tailor () W.shop (n i) A :=
  congrArg _ (Costume.billAt_self _ _ _)
end

include ha pa

private lemma charges :
    (h.lens.clasp (h.foot.src.cross _)).Rel
      (h.lens.clasp (h.grade.v (deg A)))
      (KH.changeBill (Src).tailor () W.shop (m i) A)
      (fun j => readback (P := P) (m := m) (y := y) (i := i) j A) :=
  (h.ticket.bill ha pa).rel.clasp

private lemma calib {a b} (hab : h.tint A a b) :
    P.glare y ((KH.changeBill (Src).tailor () W.shop (m i) A).pull a) =
      (KH.changeBill (Dst).tailor () W.shop (n i) A).pull b := by
  obtain ⟨t,ht,rfl⟩ := hab
  have tintPull := ht.pull (h.charges ha pa) h.lens.scales.exact
  have eq := (h.jumps.tints U i _ _ h.accepts _ _ _).mp tintPull
  rw [readback_eq] at eq
  exact eq

private lemma plate (o : (Src).Opals) (z : ℚ) :
    h.tint A (KH.high (Src).tailor () W.shop o (m i) z A)
      (KH.high (Dst).tailor () W.shop (P.gift o) (n i) z A) := by
  rw [h.capital.high_formula () o h.sound ha pa,
    h.capital'.high_formula () (P.gift o) h.sound' ha pa]
  let w := KH.word (m i) A
  have v : (h.lens.clasp (h.foot.src.cross _)).Tints
      (paid Src o z w) (fun _ => paid Dst (P.gift o) z w) :=
    (h.jumps.tints U i _ _ h.accepts _ _ _).mpr (glare_paid P y o z w)
  refine ⟨_, v.push (h.charges ha pa) h.lens.scales.exact, ?_⟩
  rw [readback_eq]

private lemma pay [Dust.ChartKit] :
    ∃ v, h.payment A (purse Src m i A) v := by
  have on := h.baked.warm.on
  have lifts : Lifts ((Dst).actor.eye ()) := fun f => ⟨f,rfl,id⟩
  have src := h.capital.key.shiny.toReady
  obtain ⟨w,matches',ex⟩ := paired_money (L := h.lens)
    (x := (Src).actor) (y := (Dst).actor)
    (r' := (Dst).actor.eye ()) (z := h.grade.v (deg A))
    (a := m i) (D := A)
    (g := fun j => (Dst).actor.billAt (n j) (m i).tray A)
    (j := i) rfl lifts h.foot.src on src (h.ticket.bill ha pa)
  refine ⟨w i, ⟨.inl ?_, .inl ?_⟩, w,matches',rfl⟩
  · exact turned_of_exposes on src h.sound ha pa (money_exposes on src _ _)
  · apply turned_of_exposes (x := (Dst).actor) on h.capital'.key.shiny.toReady h.sound' ha pa
    rw [← Costume.billAt_self]
    exact ex

end Frame

variable {P m y U}

private lemma paired [Dust.ChartKit] (he : ∀ᶠ i in U.f, Frame P m y U i) :
    ∃ v g, ∀ᶠ i in U.f, Paired P m y v g i := by
  choose! g hg using fun i (h : Frame P m y U i) A a =>
    Through.exists_tint (p := μ) (q := ν) h.grade A a
  choose! v hv using fun i (h : Frame P m y U i) A ha pa => h.pay (A := A) ha pa
  refine ⟨v,g, he.mono fun i h => ?_⟩
  refine ⟨fun ha pa a => h.calib ha pa (hg i h _ a), fun o z => ?_⟩
  exact Through.works h.grade rfl h.ticket.one
    (honest (Src).actor.a ()) (honest (Dst).actor.a ())
    (hg i h) (fun _ ha pa => h.plate ha pa o z)
    (fun _ ha st => hv i h _ ha st.plain)

public theorem agency_of_capital [Dust.ChartKit] [Legation.Airport W]
    (cap : ∀ x : Pulp W, KH.Capital x.seat.tailor W.shop) :
    Agency W where
  pairs {_ U x _ _ _} v d y := by
    apply paired (U := U)
    have j := Legation.Airport.jumps x y
    filter_upwards [(d.hit v j).accepts, d.ok.sound d.under.valid,
      (d.mirror v y).ok.sound d.under.valid] with i a s t
    exact ⟨cap _, cap _, j,a,s,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
