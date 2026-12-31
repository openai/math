module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery

/-!
# Banquet: literal authentication along a Patchwork route

The `Receipt`'s legacy deck is the route's starting deck.
Its issued weave has mixed arities according to badge labels on the three lanes.
`Weal` ties in **every participant**: through annual exact words, the new
station authenticates its syntax against this very receipt.

The rate table is a parameter too: thus one can read ink invoices on the
whole itinerary, even when literal and legacy tags have different widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}

open Patchwork

variable {p : Mount U}

def Banquet [Serre.Available.{0}]
    (x : Yearly E T) (v : ∀ i, (x i).View)
    (A : T.Patch) (L : Ribbon K) (r : I → RateCard)
    (z : p.Route (x.years v) m) : Prop :=
  ∃ n R vol,
    Receipt {p.a} p.all A m n x v p.scheme.arity (fun j => ¬ p.scheme.Color j) L R ∧
      Weal z n r R.pages vol ∧ (∀ w, p.F.White w → 0 < vol (fun j => (w j : ℝ))) ∧
      p.Stitch (x.years v) m n r R.pages vol

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
