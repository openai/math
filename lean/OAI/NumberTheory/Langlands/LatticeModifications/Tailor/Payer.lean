module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury

/-!
# Paying along an ordinary increment

Positive words, moving from A to H by an increment D. Vacancy arrow (`chipVac`)
yearwise. A coverage lemma (see proof/use in Payout):

* vacancy alignment plus near-isomorphism transfers high-word debt payment to
  lower-word cash-debt payment;
* vacancy near-surjectivity controls the raw hole at the increment;
* comparing cash with raw dye thus controls low-word debt payment.

This works for *any* coupon poses, raw cuts or plans in that square; no station-level
salary at the low word is required.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tailor

open scoped Ac
open Supply

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {g : Foundry B S} {W : WireSys B.N}
  (x : Tailor W) (s : g.Shop) (v : x.a.View) (r : (B.script S W).Record)


abbrev ReceiptCut (A : Tokens) :=
  ((x.actor s).lamp v).Cut (((x.actor s).gear r).book.v A)

abbrev creditTag (A : Tokens) (q : x.ReceiptCut s v r A) :=
  (x.port v).tag (((x.a.eye v).eval.map ((x.actor s).bill r A)).pull q)

abbrev debt (A : Tokens) (q : x.ReceiptCut s v r A)
    (k : B.Cuts S W (r.tray.currencyWord A)) : ℝ :=
  rdist (x.creditTag s v r A q) ((x.special v).sp (g.dye _ k))

abbrev cashDebt (A D H : Tokens) (q : x.ReceiptCut s v r A)
    (k : B.Cuts S W (r.tray.currencyWord H)) : ℝ :=
  rdist ((x.port v).sys.ten.cyl _ (x.creditTag s v r A q))
    ((x.special v).sp (g.cash (r.tray.currencyWord A) (r.tray.currencyWord D) k))

abbrev chipTap (D : Tokens) :=
  (x.actor s).issue r (A := D) (g.src _)

abbrev chipVac (A D H : Tokens) :=
  (x.a.eye v).eval.map (Palet.plug (x.chipTap s r D).val (((x.actor s).gear r).book.mul A D H))

abbrev chipWr (A D : Tokens) (q : x.ReceiptCut s v r A) :=
  ((x.actor s).lamp v).wr q (x.chipTap s r D).carrier

abbrev chipError (A D H : Tokens) (q : x.ReceiptCut s v r A) (p : x.ReceiptCut s v r H) :=
  rdist ((x.chipVac s v r A D H).push (x.chipWr s v r A D q)) (x.chipWr s v r H D p)


variable (A D H : Tokens)

structure Pays : Prop where
  words : CatWords (r.tray.currencyWord A) (r.tray.currencyWord D) (r.tray.currencyWord H)
  stable : g.Stable W
  hole : g.hole (r.tray.currencyWord A) (r.tray.currencyWord D)
      (r.plan (r.tray.currencyWord H)) ≤
    len _ (x.chipVac s v r A D H).range.quot
  rate q p k :
    x.cashDebt s v r A D H q k ≤ x.debt s v r H p k +
      len _ (x.chipVac s v r A D H).range.quot +
      len _ (x.chipVac s v r A D H).ker.obj +
      x.chipError s v r A D H q p
  return_rate q k z :
    x.debt s v r A q z ≤ x.cashDebt s v r A D H q k +
      rdist (g.pad (r.tray.currencyWord D) z)
        (g.cash (r.tray.currencyWord A) (r.tray.currencyWord D) k)

/-- Annual coverage along ordinary increments. -/
def PaymentLaw : Prop :=
  g.Ready → x.Quotes s r → r.Sound → (x.actor s).Staffed →
    CatWords A D H → A.Plain → D.Plain → H.Plain → H ⊆ r.tray.kit.tokens →
    x.Pays s v r A D H

end OAI.NumberTheory.Langlands.LatticeModifications.Tailor
