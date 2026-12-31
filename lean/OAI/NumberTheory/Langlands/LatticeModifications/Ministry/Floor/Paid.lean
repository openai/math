module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Yearbook
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pairing
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Almanacs of a spire

The low epoch charging laws for a floor of the peak. Both orientations.
`Paid` is purely local, with no peak mask area laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor

variable (Q : Floor r h e)

/-- Blending at epoch prices for concatenable pages of three booklets. -/
def Blends {X : Type*} {Y : Type*} {Z : Type*} (f g j : Face)
    (x : Booklet h Q.b X) (y : Booklet h Q.b Y) (z : Booklet h Q.b Z)
    (R : X → Y → Z → Prop) : Prop :=
  ∀ᶠ i in r.U.f, ∀ α β γ,
    payOK f (Q.D.tray i) α → payOK g (Q.D.tray i) β → payOK j (Q.D.tray i) γ →
    CatWords α β γ →
    ∃ proto,
      (x.wallet (Q.year i) α).BlendAt (y.wallet (Q.year i) β) (z.wallet (Q.year i) γ)
        (Q.b.mul α β γ) proto R

abbrev Same {X : Type*} (f : Face) (x : Booklet h Q.b X) : Prop :=
  Q.Blends f f f x x x fun a b c => a = c ∧ b = c

/-- Blending a whole page with one side. -/
abbrev Mixed {X : Type*} (d : Bool) (x : Booklet h Q.b X) (loc : s.Pair → X) : Prop :=
  Q.Blends r.F (wing r s d).F r.F Q.Z x Q.Z fun a b c => a = c ∧ b = loc c


abbrev almanac {X : Type*} (x : Bool → Booklet h Q.b X)
    (loc : Bool → s.Pair → X) (d : Bool) : Almanac h Q.b X X s.Pair where
  west := x d
  east := x (!d)
  joint := Q.Z
  l := loc d
  r := loc (!d)
  S := {s.slot d}
  T := {s.slot (!d)}
  W := Q.W

/-- Joint pricing on the raw pair, single-slot pricing at the province. -/
abbrev book (d : Bool) := Q.almanac Q.uni e.loc d

structure Paid : Prop extends Q.Basic where
  slots : r.F.slots = s.slots
  print (d : Bool) : (Q.book d).Print r Q.D Q.c
  same : Q.Same r.F Q.Z
  mixed (d : Bool) : Q.Mixed d (Q.uni d) (e.loc d)

abbrev Coupled (s : Spire l) (r : PIT.Station I) (h : Holders L) : Prop :=
  ∀ d, h.Paired r {s.slot d} {s.slot (!d)}

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
