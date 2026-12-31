module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Written
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Temper

/-!
# Printing a deck from a booklet

Three layers:

* `PlainPage`: word using all designated slots (at the payout),
  no marking required
* `Printing`: station faithfully sees the deck, books and rates;
* `Imprint`: years are economically aligned at each payable badge-word,
  regardless of width bounds or marking.

Derived readings through `PrintingKit`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}

structure PlainPage (s : Station I) (A : I → Tokens) : Prop
    extends Allowed s.U s.K s.F A where
  plain : ∀ᶠ i in s.U.f, (A i).Plain
  supports : ∀ᶠ i in s.U.f, s.F.supports (A i).width
  slots : ∀ᶠ i in s.U.f, (A i).pay.slots = s.F.slots

structure payOK (F : Face) (T : Tray) (α : Badges) : Prop where
  subset : α ⊆ T.badges
  face : α.face ⊆ F
  slots : α.slots = F.slots

/-- Every badge is slower than one in the other word (same slot). -/
def lags (T : Tray) (β α : Badges) : Prop :=
  ∀ y ∈ β, ∃ x ∈ α, x.slot = y.slot ∧ T.lags y x

variable (s : Station I) (D : Deck s.U) (c : I → Vacuum.RateCard)

structure Printing (b : Books h.gears) : Prop where
  valid : D.Valid
  kit : s.K =ᶠ[s.U.f] D.kit
  sorted : ∀ᶠ i in s.U.f, (c i).Sorted (D.tray i)
  scale : ∀ᶠ i in s.U.f, ∀ t ∈ (D.kit i).tokens, ∀ n k, t.kind = .mark n k →
    (s.s i).factor t = (c i).scale.factor t
  written : ∀ᶠ i in s.U.f, Written (N := M.N i) (D.tray i) (b i) (M.R i)

namespace Booklet

variable {b : Books h.gears} {S : Type*}

/-- Economically aligned badge-words. -/
structure Imprint (l : Booklet h b S) (W : ℝ) : Prop where
  pos : 0 < W
  alignment : ∀ᶠ t in s.U.f, ∀ α, payOK s.F (D.tray t) α →
    let V := D.epoch.inn t
    let r := l.wallet V α
    (∃ x, r.Fiscal x) ∧ r.Printable (holders h) ∧
    ∀ᶠ i in V.f,
      (l.page α i).stall.width * W = (h i).width ∧
      (l.page α i).stall.unit = (c i).unit α
  deep (k : ℝ) : 0 ≤ k →
    ∀ᶠ t in s.U.f, ∀ α, payOK s.F (D.tray t) α →
      (l.wallet (D.epoch.inn t) α).crate.Deep k

end Booklet

variable {s D c}

/-- Readings. -/
structure Printing.Claims (b : Books h.gears) (s : Station I)
    (D : Deck s.U) (c : I → Vacuum.RateCard) : Prop where
  page {A} : PlainPage s A →
    ∀ᶠ t in s.U.f, payOK s.F (D.tray t) (A t).pay ∧
      Reads b (D.epoch.inn t) A (A t).pay
  mul {A B C} : PlainPage s A → PlainPage s B → PlainPage s C →
    (∀ᶠ i in s.U.f, CatWords (A i) (B i) (C i)) →
    ∀ᶠ t in s.U.f, ReadsMul b (D.epoch.inn t) A B C (A t).pay (B t).pay (C t).pay
  width {A u} : PlainPage s A → Tendsto (fun i => s.here (A i).width) s.U.f (𝓝 u) →
    Tendsto (fun i => s.here (A i).pay.width) s.U.f (𝓝 u)
  rate {x A m} : OrdMark s x A m →
    ∀ᶠ i in s.U.f, (c i).unit (A i).pay = s.unit m i
  slow {x A m B} : OrdMark s x A m → PlainPage s B → Fits s A m B →
    ∀ᶠ i in s.U.f, lags (D.tray i) (B i).pay (A i).pay

class PrintingKit : Prop where
  ord {I : Type} {s : Station I} {x A m} :
    OrdMark s x A m → PlainPage s A
  steps {I : Type} {s : Station I} {x A} :
    s.F.White x → Steps s x A → PlainPage s A
  claims {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
    {s : Station I} {D : Deck s.U} {c : I → Vacuum.RateCard} {b : Books h.gears} :
    Printing s D c b → Printing.Claims b s D c

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
