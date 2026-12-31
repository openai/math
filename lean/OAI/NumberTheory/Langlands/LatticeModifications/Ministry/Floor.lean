module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays

/-!
# Pricing floor

Pose wallets for slots of a peak, relative to one fixed pricing station
("wheel"). These prices are the year-local raw material for the annual
calculations at peak masks; they are insensitive to repricing of sales.

`Floor` data; `Floor.unary` gives either unary period at its ledger's knobs;
`Floor.screen` joint price panels before mounting to a family of masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

/-- Pricing station restricted to one of the slots. -/
abbrev wing (r : PIT.Station I) (s : Spire l) (d : Bool) : PIT.Station I :=
  r.onSlots {s.slot d}

structure Floor (r : PIT.Station I) (h : Holders L) (e : Eagle s Ω) where
  D : Deck r.U
  c : I → Vacuum.RateCard
  lit (i : I) : (L i).Lit
  W : ℝ
  b : Books h.gears
  /-- Joint booklet on raw pair sites. -/
  Z : Booklet h b s.Pair
  /-- Booklets for single slots on province sites. -/
  uni : Bool → Booklet h b e.P.O.S
  /-- Booklets for single slots on raw sites. -/
  raw : Bool → Booklet h b s.q.Pair
  /-- Unary shape maps on pigments. -/
  color (d : Bool) : ((wing r s d).F → ℝ) →ₗ[ℝ] (S.clock.Pigment → ℝ)

namespace Floor

variable (Q : Floor r h e)

abbrev year (i : I) : UFrame I := Q.D.epoch.inn i

/-- Raw wallet at pair sites. -/
abbrev wallet (i : I) := Q.Z.wallet (Q.year i)

/-- Tags at raw site prices. -/
def tag (a : s.Pair → ℝ) : h.Panel := Q.Z.pin Q.year fun _ => a

/-- Displayed plate of the joint price schedule. -/
def screen (a : s.Pair → ℝ) : PIT.Plate L := (Q.tag a).screen

/-- Unary period at province sites. -/
def unary (d : Bool) : Custodian.Period (wing r s d) h e.P.O where
  lit := Q.lit
  D := Q.D
  c := Q.c
  b := Q.b
  booklet := Q.uni d
  W := Q.W
  paint := Q.color d

/-- Basic price-floor checks, including unary periods. No pairing/geometry of
coupons here besides Eagle validity: those are separate conditions. -/
structure Basic : Prop where
  eagle : e.Valid
  printing : Printing r Q.D Q.c Q.b
  imprint : Q.Z.Imprint r Q.D Q.c Q.W
  good (d : Bool) : (Q.unary d).Good
  deep : h.Deep r.U

namespace Basic
variable {Q}

lemma sleeve (q : Q.Basic) : ∀ᶠ i in r.U.f, Sleeve (h i) :=
  (q.good false).sleeve

lemma valid (q : Q.Basic) : h.Valid r.U :=
  q.sleeve.mono fun _ s => s.valid

end Basic

end Floor

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
