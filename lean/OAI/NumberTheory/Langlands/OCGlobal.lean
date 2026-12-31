module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link

/-!
# Global consequences (interface)

Paper 1, Definition `amb:ordinary`: rank normalization of bundles,
structural isos for biproducts, graph estimate, scalar law,
calibration (including at rational primes).

Also splitting of ordinary twists at places, coherent line links
between places and hence central trivializations.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections


/-- The ordinary data over a single field have the expected bundle
ranks and laws. -/
class WireAPI : Prop where
  neutral_wire {s : Scale} {R : Arith} {F : LField}
      {d : Data s R} (h : d.Good F) (A : Wire s) : (d.obj A).Neutral
  rank_wire {s : Scale} {R : Arith} {F : LField}
      {d : Data s R} (h : d.Good F) (A : Wire s) : (d.obj A).rank = A.space.rank
  /-- In particular ordinary data provide neutrals of all ranks. -/
  all_ranks {s : Scale} {R : Arith} {F : LField}
      {d : Data s R} (h : d.Good F) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : R.Bundle, C.Neutral ∧ C.rank = t
  height {s : Scale} {R : Arith} {F : LField}
      {d : Data s R} (h : d.Good F) (A B : Wire s) {M} {m : Divisor s F}
      (hb : Mat.Budget M m) (hm : 0 ≤ m) :
      ((-(d.obj A).rank * m.deg : ℝ) : EReal) ≤
      ((d.obj A).bip (d.obj B)).d (d.map A B M).graph
  /-- Integral structural iso for direct sum, prescribed on projections. -/
  bip_iso {s : Scale} {R : Arith} {F : LField}
      {d : Data s R} (h : d.Good F)
      (A B : Wire s) (heq : A.space.grade = B.space.grade) :
    ∃ e : IsoA (d.atom (A.space.bip B.space)).obj ((d.obj A).bip (d.obj B)).obj,
      (d.atom (A.space.bip B.space)).map (d.obj A) (e.hom ≫ₐ bip.fst) =
        d.map (F := F) (.leaf (A.space.bip B.space)) A (.fst _ _) ∧
      (d.atom (A.space.bip B.space)).map (d.obj B) (e.hom ≫ₐ bip.snd) =
        d.map (F := F) (.leaf (A.space.bip B.space)) B (.snd _ _)

namespace Data.Good
export WireAPI (neutral_wire rank_wire all_ranks height bip_iso)
end Data.Good

/-- The positive prime-power scalar at requested depth, for calibration. -/
@[expose] def primeScalar (s : Scale) (p : Nat.Primes) (h : ℝ) :
    Mat (.unit s) (.unit s) (⊥ : LField) :=
  .scalar fun i ↦ (p.val : (⊥ : LField)) ^ ⌈h * s.K i / Real.log p.val⌉₊

class PathAPI : Prop where
  /-- Twists trivial away from their support. -/
  away {s : Scale} {B : Base} (r : Realization s B) {F : LField}
      {v : Place F} {m : Divisor s F} (hm : 0 ≤ m) (hv : m.coeff v = 0) :
    (r.twist m).Away (B.place F v)
  /-- Every twist splits at every place of its base field. -/
  split {s : Scale} {B : Base} (r : Realization s B) {F : LField}
      (m : Divisor s F) (v : Place F) :
    (r.twist m).Split (B.place F v) (m.coeff v)
  /-- Splitting at a subfield when coefficients agree over that place. -/
  split_below {s : Scale} {B : Base} (r : Realization s B) {E F : LField}
      (m : Divisor s F) (h : E ≤ F) (v : Place E) (b : ℝ)
      (hm : ∀ w : Place F, w.restrict (LField.incl h) = v → m.coeff w = b) :
    (r.twist m).Split (B.place E v) b
  split_of_coeff {s : Scale} {B : Base} (r : Realization s B) {F : LField}
      (m : Divisor s F) (p : Nat.Primes) (b : ℝ)
      (h : ∀ v : FinPlace F, v.p = p → m.coeff (.finite v) = b) :
    (r.twist m).Split (B.prime p) b
  /-- Calibration, general form. -/
  calibration {s : Scale} {B : Base} (r : Realization s B) {F : LField}
      (v : Place F) (A C : Wire s) {M} {m : Divisor s F} (hb : Mat.Budget M m)
      {a b : ℝ} (hd : m.coeff v ≤ a - b) :
    (B.place F v).spRat a b ((r.obj A).bip (r.obj C)) (r.map A C M).graph =
      (B.place F v).spRat a b ((r.obj A).bip (r.obj C)) (Mor.graph 0)
  /-- Prime calibration: graph specializes as for the zero arrow through
  the requested width. -/
  prime {s : Scale} {B : Base} (r : Realization s B) (p : Nat.Primes) (h : ℝ) (hh : 0 < h) :
    (primeScalar s p h).Admissible ∧
    (B.prime p).spRat 0 h (B.R.unit.bip B.R.unit) (r.map .one .one (primeScalar s p h)).graph =
      (B.prime p).spRat 0 h (B.R.unit.bip B.R.unit) (Mor.graph 0)
  scalar_one {B : Base} (h : B.Ordinary) : B.scalar 1 = aid _
  scalar_mul {B : Base} (h : B.Ordinary) (x y) :
    B.scalar (x * y) = B.scalar x ≫ₐ B.scalar y
  scalar_add {B : Base} (h : B.Ordinary) (x y) :
    B.scalar (x + y) = B.scalar x + B.scalar y
  link {B : Base} (h : B.Ordinary) {F : LField} (v w : Place F) :
    Nonempty ((B.place F v).Link (B.place F w))
  central {B : Base} (h : B.Ordinary) {F : LField} (v : Place F) :
    Nonempty (B.place F v).Central

namespace Realization
export PathAPI (away split split_below split_of_coeff calibration prime)
end Realization

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.Base.Ordinary
export OC.PathAPI (scalar_one scalar_mul scalar_add link central)
end OAI.NumberTheory.Langlands.Base.Ordinary
