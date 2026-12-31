module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Heading
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KTest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend

/-!
# Duplex rates

An audience-rate recipe. For a family of lamps, quotes are ordinary
plates at each yaw: high (`false`), low (`true`). A zone determines
when needed; at least Live.

Here: data + ordinary entry tests; used with a Valid heading.
Further payment and issuer applications use more conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

structure Duplex (p : Lamps M) (D : Type) where
  zone : Qty → D → Prop
  cut : D → Bool → Plate p

def Lamps.τ (p : Lamps M) : Scalars p := fun i => (p i).τ

variable {p : Lamps M}

/-- Price of readout high modulo low. -/
def plateQuote (s : Station I) (P Q : Plate p) (A : I → Tokens) (m : I → Marker)
    (i : I) : ℝ :=
  (p i).ν ((P.cut i (A i)).defect (Q.cut i (A i))) / s.unit m i

namespace Duplex
variable {D ι : Type} (d : Duplex p D)

def Zone (v : Entry I D) := d.zone v.width v.yaw

abbrev hi (a : D) := d.cut a false
abbrev lo (a : D) := d.cut a true

variable (s : Station I)

/-- An exact rate quote. -/
def Quote (x : Qty) (a : D) (r : ℝ) : Prop :=
  ∀ A m, OrdMark s x A m → Tendsto (plateQuote s (d.hi a) (d.lo a) A m) s.U.f (𝓝 r)

/-- Bounded price test. -/
def Bounded (x : Qty) (a : D) : Prop :=
  ∀ A m, OrdMark s x A m →
    ∃ r, ∀ᶠ i in s.U.f, plateQuote s (d.hi a) (d.lo a) A m i ≤ r

variable [AddCommGroup D]

structure Rates (h : Heading D ι) : Prop where
  white {x a} : d.zone x a → s.F.White x
  zone {x a} : h.live x a → d.zone x a
  low {x a} : d.zone x a → OrdLE s x (d.lo a) (d.hi a)
  anti {x a b} : d.zone x a → d.zone x b → h.relax a b →
    ∀ c, OrdLE s x (d.cut a c) (d.cut b c)
  kill {x a} : h.live x a → OrdLE s x ((d.hi a).push p.τ) (d.lo a)
  bounded {x a} : h.live x a → d.Bounded s x a

/-- Shadow valid as an increment wherever we evaluate. -/
def Raises (y : Qty) (b : D) :=
  ∀ x a, d.zone x a → d.zone (x+y) (a+b)

/-- Mixed criterion for authentic columns through a plate.
Includes required raising of the zone.

`k`: also certify zero. -/
structure Pays (y : Qty) (b : D) (Q : Plate p) (k : Bool := false) : Prop where
  raises : d.Raises y b
  free {x a} : d.zone x a → ∀ c, OrdFree s x (d.cut a c)
  blend {x a} : d.zone x a → ∀ c, OrdBlend s x y (d.cut a c) Q (d.cut (a+b) (c || k))

/-- All quoted plates at live fees pay. -/
def Sales (h : Heading D ι) :=
  ∀ y b, h.live y b → ∀ c, d.Pays s y b (d.cut b c) c

/-- Squeeze at fixed width. -/
def Strict : Prop :=
  ∀ x a, d.zone x a → ∀ c, Squeeze s x x (d.cut a c) (d.cut a c)

/-- Squeeze + persistence of zone under widening. -/
def Stretch : Prop :=
  ∀ x a, d.zone x a → ∀ y, s.F.White y → x ≤ y →
    d.zone y a ∧ ∀ c, Squeeze s x y (d.cut a c) (d.cut a c)

/-- Convenient regular schedule, for one plate family at one station. -/
structure Regular (h : Heading D ι) : Prop extends d.Rates s h where
  stretch : d.Stretch s
  sales : d.Sales s h

end Duplex

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
