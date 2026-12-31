module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Played
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Receipted strands are closed under finite joins

Idea: each cut in the raw seat carries a dye in the rank system,
and therefore a unary plate upper bound on its quotient income. If
this bound is asymptotically sharp and its plate self-squeezed, then
we can join such strands: the price tags go to **meet**, still squeezed,
and sharpness follows immediately by modularity (the auxiliary price
for the raw meet goes to join).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply KH Solo Filter
open scoped _root_.Topology

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}


namespace Solo.Seat

open PIT

variable (x : Seat W) {I : Type} {U : UFrame I} (g : Face) (d : Deck U)
    (m : (x.script.theme I).Records)

local notation "π" => Podium.stand 0 m U g

def diff (p : x.Strand) (P : x.Palette m) (A n i) :=
  plateQuote π ⊤ P A n i - rk (p (glyph d A i)) / x.rate g d m A n i

/-- Price ticket and conservation at this yaw-width experiment. -/
def PaidOn (w : Qty) (p : x.Strand) :=
  ∃ P, x.Sponsors m p P ∧ Squeeze π w w P P ∧
    ∀ A n, Tier d g 3 w A n → Tendsto (x.diff g d m p P A n) U.f (𝓝 0)

lemma diff_rule (p q : x.Strand) (P Q : x.Palette m) (A n i) :
    x.diff g d m (p ⊔ q) (P ⊓ Q) A n i + x.diff g d m (p ⊓ q) (P ⊔ Q) A n i =
      x.diff g d m p P A n i + x.diff g d m q Q A n i := by
  unfold diff
  rw [sub_add_sub_comm, ← add_div, Pi.sup_apply, Pi.inf_apply,
    Ranked.rk_sup_add_rk_inf, add_comm (plateQuote ..),
    quote_rule, add_div, sub_add_sub_comm]

lemma paidOn_bot (w : Qty) : x.PaidOn g d m w ⊥ :=
  ⟨⊤, fun _ _ => le_top, .top, fun _ _ _ =>
    tendsto_const_nhds.congr fun _ => by
      unfold diff
      have e (w) : rk (⊥ : W.bg.Cuts S x.sys w) = 0 := x.sys.len.bot
      rw [quote_top, Pi.bot_apply, e, zero_div, sub_self]⟩

variable {x g d m} {w : Qty}

lemma Played.paidOn (h : W.shop.Official) (c : x.tailor.Conductive)
    (a : x.actor.Staffed) {b o}
    (u : x.Played g d m w b o) : x.PaidOn g d m w (o b) :=
  ⟨_, x.sponsors_brow m h c a o b, u.sq, u.equals⟩

variable [Dust.ChartKit] {f}
    (r : W.foundry.Ready) (h : x.actor.Ready)
    (a : (x.years I).Age U (x.dials I) f d g m)

include r h a

lemma Sponsors.diff_nonpos {p P} (sp : x.Sponsors m p P)
    {A n} (t : Tier d g 3 w A n) :
    ∀ᶠ i in U.f, x.diff g d m p P A n i ≤ 0 := by
  have pr := Carousel.prism a.decks.kit t
  filter_upwards [a.sound, a.decks.tray, pr.allowed.valid, t.plain] with i so tray ok pl
  have u := sp.quote_le r h π A n i so ok pl
  have eq : (m i).tray.currencyWord (A i) = glyph d A i :=
    congrArg (fun t : Tray => t.currencyWord (A i)) tray
  rw [eq] at u
  exact sub_nonpos.mpr u

lemma PaidOn.sup {p q} (hp : x.PaidOn g d m w p) (hq : x.PaidOn g d m w q) :
    x.PaidOn g d m w (p ⊔ q) := by
  obtain ⟨P, s, sq, lim⟩ := hp
  obtain ⟨Q, s', sq', lim'⟩ := hq
  refine ⟨_, s.sup s', .inf
    (.mono (plate_le x m _ fun _ _ => inf_le_left) sq (plate_le x m _ fun _ _ => le_rfl))
    (.mono (plate_le x m _ fun _ _ => inf_le_right) sq' (plate_le x m _ fun _ _ => le_rfl)), ?_⟩
  intro A n t
  have lower := (lim A n t).add (lim' A n t)
  rw [add_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
    ((s.sup s').diff_nonpos r h a t)
  filter_upwards [(s.inf s').diff_nonpos r h a t] with i hi
  rw [← diff_rule]
  exact add_le_of_nonpos_right hi

lemma paidOn_family {M : Type} (p : M → x.Strand) (s : Finset M)
    (hp : ∀ j, x.PaidOn g d m w (p j)) :
    x.PaidOn g d m w (s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact paidOn_bot ..
  | @insert j _ _ ih => rw [Finset.sup_insert]; exact (hp j).sup r h a ih

end Solo.Seat

end OAI.NumberTheory.Langlands.LatticeModifications
