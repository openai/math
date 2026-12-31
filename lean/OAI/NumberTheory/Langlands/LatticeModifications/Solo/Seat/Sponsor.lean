module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Dye
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance

/-!
# A coat of dye survives as a lower bound on the plate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat

open ArithmeticIntersections Arith Supply PIT

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}

variable (x : Seat W)
  {I : Type} (m : (x.script.theme I).Records)

/-- A slice of the opals (no yaw index needed for the dye estimate). -/
abbrev Strand := ∀ w, W.bg.Cuts S x.sys w

abbrev Palette := Plate ((x.years I).lamp m)

abbrev barrel (r : x.script.Record) (A : Tokens) :=
  (x.actor.eye ()).eval.map (x.actor.bill r A)

/-- Every yearly plate contains the image of the specified raw dye. -/
def Sponsors (p : x.Strand) (Q : x.Palette m) : Prop :=
  ∀ i A, let w := (m i).tray.currencyWord A
    (x.barrel (m i) A).push (x.stain w (p w)) ≤ Q.cut i A

lemma sponsors_brow (h : W.shop.Official) (d : x.tailor.Conductive)
    (a : x.actor.Staffed) (o : x.Opals) (b : ℚ) :
    x.Sponsors m (o b) (XP.brow (x.lights o I) m b) := by
  intro i A w
  have pg : ((x.actor.eye ()).eval.map (o.peg W.foundry x.tailor b w)).range =
      x.stain w (o.gem b w) := o.peg_range h d a b w ()
  change _ ≤ if b = 0 then ⊤ else (x.bank o).coupon () (m i) b A
  split
  · exact le_top
  · unfold Costume.Treasury.coupon Costume.Treasury.award
    rw [AF.map_seq, Mor.range_seq]
    refine (x.barrel (m i) A).push_mono ?_
    refine le_trans ?_ pg.ge
    apply x.stain_antitone
    unfold Backdrop.Opals.gem
    split
    · exact bot_le
    · exact le_rfl

variable {x m} {p q : x.Strand} {P Q : x.Palette m}

lemma Sponsors.sup (hp : x.Sponsors m p P) (hq : x.Sponsors m q Q) :
    x.Sponsors m (p ⊔ q) (P ⊓ Q) := by
  intro i A w
  exact le_inf
    (le_trans ((x.barrel _ _).push_mono (x.stain_antitone w le_sup_left)) (hp i A))
    (le_trans ((x.barrel _ _).push_mono (x.stain_antitone w le_sup_right)) (hq i A))

lemma Sponsors.inf (hp : x.Sponsors m p P) (hq : x.Sponsors m q Q) :
    x.Sponsors m (p ⊓ q) (P ⊔ Q) := by
  intro i A w
  rw [Pi.inf_apply, stain_inf]
  erw [Mor.push_sup]
  exact sup_le_sup (hp i A) (hq i A)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat
