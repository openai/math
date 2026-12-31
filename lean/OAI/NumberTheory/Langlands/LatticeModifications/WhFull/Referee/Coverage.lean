module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Season

/-!
# Wage coverage through arbitrary splits

Authenticate the wage used in a record test:
any receipt ticket, at any positive stamped sheet;
either strict or loose width approach.
Issue full receipt and reply credentials, also
through renewal at the same width and through
an enlargement of the testing palette.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

open Bursary Impeller FairCut EyeYear

/-- Assay on which authority for ordinary terms is needed. -/
structure Eligible (s : Station I) (b : Bool) (y : Qty) (A : I → Tokens) (m : I → Marker) :
    Prop extends Pad.Broad s y A m where
  strict : b = false → OrdMark s y A m

def Coupon (s : Station I) (b : Bool) (y : Qty) {p : Lamps M} (A Q : Plate p) : Prop :=
  if b then Renewal s y A Q else Q = A

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
  {P : Bonus.Port K T} {S : RollSheet P} (u : Ticket P S)

section
variable (P)

abbrev atFace (F : Face) := P.m.station P.U F

abbrev atPad (F : Face) (d : ℚ) := {atFace P F with pad := d}

abbrev Valid (F : Face) := ({ P with F } : Bonus.Port K T).Valid

abbrev mark := P.bill.stamp.mark
end

/-- A hearing: policy activated, with a floor at which to issue
receipt credentials and reply to challenges. -/
structure Hearing (F : Face) (b : Bool) (y : Qty) (Q : Fee P) (d : ℚ) (x : Qty) : Prop where
  atStrict : b = false → d = 0 ∧ x = y
  floor : Floor F b d x y
  aboard : Aboard (atPad P F d) P.v.lamp
  balanced (i) : (P.v.lamp i).Balanced
  spark {a : Batch P.M.N} :
    Warm (atFace P F) b y (mark P) a → Spark (atPad P F d) x (asReal y) (mark P) a
  docket : Docket P.U F d x (asReal y) (mark P) u.r
  fair : Fair (atPad P F d) x (asReal y) (mark P) Q

structure Audience (F : Face) (b : Bool) (y : Qty) (Q : Fee P) (w : Sb u.vault) : Prop where
  warm : Warm (atFace P F) b y (mark P) S.box
  price (v : Ticket P S) : v.wage Q = w
  hearing : ∃ d x, Hearing u F b y Q d x
  receipt {z} :
    Picks P.U (entries (flag S.box (mark P)) u.r) z →
      Eligible (atFace P F) b y (fun i => (z i).r.root) (fun i => (z i).m)
  ordinary {a : Batch P.M.N} :
    Warm (atFace P F) b y (mark P) a → Plain P.U a →
    ∀ {A}, Picks P.U a.words A → Eligible (atFace P F) b y A (mark P)
  answers {a : Batch P.M.N} :
    Warm (atFace P F) b y (mark P) a → Plain P.U a → Halo.Answers F u.ok Q a w
  trial {a : Batch P.M.N} {R} :
    Warm (atFace P F) b y (mark P) a → Plain P.U a →
    Trial (atFace P F) (mark P) a Q R →
    Halo.Answers F u.ok R a w

/-- Wider-palette pricing criterion: same strict ordinary pricing. -/
structure Wider (F : Face) (y : Qty) (A B : Fee P) : Prop where
  sub : P.F ⊆ F
  slots : P.F.slots = F.slots
  valid : Valid P F
  sq : Squeeze (atFace P F) y y B B
  le : OrdLE (station P) y A B
  ge : OrdLE (station P) y B A

structure Covers (b : Bool) (y : Qty) (A Q : Fee P) : Prop where
  direct : Audience u P.F b y Q (u.wage Q)
  exists_renewal : ∃ R, Renewal (station P) y A R
  loose {R} :
    Renewal (station P) y A R →
    Audience u P.F true y R (u.wage Q)
  wider_exists {F B} :
    Wider F y A B → ∃ R, Renewal (atFace P F) y B R
  wider {F B R} :
    Wider F y A B → Renewal (atFace P F) y B R →
    Audience u F true y R (u.wage Q)
  wider_strict (h : b = false) {F B} :
    Wider F y A B → Audience u F b y B (u.wage Q)

class CoverageLaw : Prop where
  covers {I : Type} [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
      {P : Bonus.Port K T} {S : RollSheet P} {b : Bool} {y : Qty} {A Q : Fee P}
      (u : Ticket P S) :
    P.Valid → Amber P b S → S.tag.width = y →
    Squeeze (station P) y y A A → Coupon (station P) b y A Q →
    Covers u b y A Q

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
