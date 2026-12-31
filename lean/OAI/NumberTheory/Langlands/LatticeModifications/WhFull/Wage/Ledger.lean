module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Testing for horizontal records on the wide tester

Part of verifying W in P4 §§99,101.
We're talking about testing whether a given arrow of records
represents the vanishing of sections along a center.
Here we verify a criterion through a wide tester category.

We define a Reader and a warrant of redemption (`Redeems`)
of this Reader to a domestic presentation.
`Cashier`: issuance of this warrant.
`ClaimLaw`, `AwardLaw`: the Trace and Exchange
applications of the warrant here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  (P : Bonus.Port K T) (c : Seal.Mode)

abbrev room := (P.x.venue P.U c P.F P.m).C.Obj
abbrev stationW := P.m.station P.U P.F
abbrev Word := P.A.seed.Obj
abbrev gen (w : Word P) : room P c := (P.A.gen c).obj w

abbrev Squeezed (A : Fee P) (y : Qty) := Squeeze (stationW P) y y A A

def Stout (A : Fee P) : Prop := ∀ᶠ y in upper P.F, Squeezed P A y

/-- One viewer and one root. Sites are tester packets. -/
structure Reader where
  loose : Bool
  Y : Mint P.heart
  root : room P c
  Site : Type
  rank : Site → ℝ
  live : Site → Prop
  stamp : Site → RollSheet P
  see : Site → (room P c ⥤ Y.metal.C.Obj)
  frame (p) : live p → ((see p).obj root ≅ Y.up.obj (deposit P (stamp p)))

namespace Reader

variable {P c} (r : Reader P c)

abbrev qty (p) := (r.stamp p).tag.width
abbrev ticket (p) := Ticket P (r.stamp p)

def Takes (y : Qty) (A Q : Fee P) : Prop :=
  if r.loose then Bursary.Renewal (stationW P) y A Q else Q = A

/-- The viewed arrow is inclusion of the price through the raw receipt. -/
def Reads (p) (h : r.live p) (u : r.ticket p) (Q : Fee P)
    {X : room P c} (f : X ⟶ r.root) : Prop :=
  Shows P r.Y (r.stamp p) Q u ((r.see p).map f) (r.frame p h).hom

/-- Warrant: via `γ` to a domestic generator, this assignment of readings
redeems to the domestic one. -/
structure Redeems (w : Word P) (γ : r.root ≅ gen P c w) : Prop where
  ticket (p) : r.live p → Nonempty (r.ticket p)
  viable (y) : P.F.White y → ∃ p, r.qty p = y ∧ r.live p ∧ r.rank p = 1
  inside (p) : (∀ j ∈ P.F, 0 < r.qty p j) → r.live p
  issue (A y) : Squeezed P A y → ∃ Q, r.Takes y A Q
  link (p) (h : r.live p) (u : r.ticket p) :
    ∃ e : Stern.Eyed P.U P.F P.m c w,
      e.qty = r.qty p ∧ e.Y = r.Y ∧ P.bill.test.rank e.p = r.rank p ∧
      ∀ A Q, Squeezed P A (r.qty p) → r.Takes (r.qty p) A Q →
      ∀ {X} (f : X ⟶ r.root),
        (r.Reads p h u Q f ↔ e.Shows A (f ≫ γ.hom))

/-- Readings high in the positive domain: all packets,
any renewal, any valid receipts. -/
def Positive (A : Fee P) {X} (f : X ⟶ r.root) : Prop :=
  ∀ᶠ y in upper P.F, ∀ p, r.qty p = y →
    ∀ h u Q, r.Takes y A Q → r.Reads p h u Q f

/-- Just one rank-one site at each high total width. -/
def Sparse (A : Fee P) {X} (f : X ⟶ r.root) : Prop :=
  ∀ᶠ y in upper P.F, ∃ p, r.qty p = y ∧ r.rank p = 1 ∧
    ∃ h u Q, r.Takes y A Q ∧ r.Reads p h u Q f

end Reader

variable {P c}

/-- Trace application. Domestic records read on all wide sites
and are pinned by even sparse readings there. -/
structure Claim (r : Reader P c) (A : Fee P) (w) (γ : r.root ≅ gen P c w) : Prop where
  positive {X} {f : X ⟶ r.root} :
    Stern.Pos P.U P.F P.m c w A (f ≫ γ.hom) → r.Positive A f
  sparse {X} {f : X ⟶ r.root} : r.Positive A f → r.Sparse A f
  once {X} {f : X ⟶ r.root} :
    r.Sparse A f → Stern.Once P.U P.F P.m c w A (f ≫ γ.hom)
  iff_sparse (h : Stern.Active P.U P.F P.m c w)
    (ex : ∃ X, ∃ g : X ⟶ gen P c w, Stern.Pos P.U P.F P.m c w A g)
    {X} {f : X ⟶ r.root} :
    r.Sparse A f ↔ Stern.Pos P.U P.F P.m c w A (f ≫ γ.hom)

abbrev badge (P : Bonus.Port K T) (t : XP.Narrow P.x) (a y : ℚ) : Fee P :=
  (t.duo P.F a P.m).hi y

/-- Pair application. Also affirmative single-width readings. -/
structure Award (r : Reader P c) (t : XP.Narrow P.x) (a y : ℚ)
    (w) (γ : r.root ≅ gen P c w) : Prop where
  sees {z X} {f : X ⟶ r.root} :
    Wh t P.U P.F a P.m c z w y (f ≫ γ.hom) →
    ∀ p h u Q, XP.Live P.F a (r.qty p) y →
      r.Takes (r.qty p) (badge P t a y) Q → r.Reads p h u Q f
  sq (q) : XP.Live P.F a q y → Squeezed P (badge P t a y) q
  highsq : Stout P (badge P t a y)
  sparse (hc : c.up) (z) {X} {f : X ⟶ r.root} :
    r.Sparse (badge P t a y) f ↔ Wh t P.U P.F a P.m c z w y (f ≫ γ.hom)
  positive (hc : c.up) (z) {X} {f : X ⟶ r.root} :
    r.Positive (badge P t a y) f ↔ Wh t P.U P.F a P.m c z w y (f ≫ γ.hom)

end

class ClaimLaw : Prop where
  claim [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {P : Bonus.Port K T} {c} {r : Reader P c} {A w γ} :
    r.Redeems w γ → Stout P A → Claim r A w γ

class AwardLaw : Prop where
  award [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {P : Bonus.Port K T} {c} {r : Reader P c} {t : XP.Narrow P.x} {a b s y w γ} :
    t.Backed P.U P.F a P.m b s → 0 ≤ y → r.Redeems w γ → Award r t a y w γ

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
