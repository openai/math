module

public import OAI.NumberTheory.Langlands.OC.Data.BoundedAct
public import OAI.NumberTheory.Langlands.OC.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Prime incarnation

Interface for simultaneous literal local diagrams and directed prices in Measurements
at all evaluation samples of a given (rational) prime. Local matrix action based on
ordinary coordinates, allowing matrices over a fixed finite extension of Qp (which
extension is not prescribed). Comparison with the generic action after any field
embedding prescribed by the tower and the evaluation. The comparison is boxed with
a scalar endomorphism seen to be nonzero at the evaluation, enough by price
multiplicativity.

`PrimeAct` + `PrimeAct.Law`: extra data and laws.
`HavePrimeAct`: theorem that such data exist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

/-- Evaluated support witness for a bounded scalar action. -/
def ArithmeticIntersections.Arith.Place.Eval.Seeks {R : Arith} {u : R.Place} [u.Central] [SlopeTensor R]
    (e : u.Eval) (a : Mor (tUnit u.L) (tUnit u.L)) : Prop :=
  ∃ w : Mor (u.formal R.unit) (u.formal R.unit),
    (bd _).map w = u.bounded.map a ∧ 0 < e.length.rk ((win 1).map w)

variable {B : Base} {s : OC.Scale} {T : PlaceTower} {p : Nat.Primes}

/-- A path is compatible with the evaluation. -/
def PlaceTower.Path.Picked (q : T.Path p) (e : (B.prime p).Eval) : Prop :=
  ∀ n, e.Picks (B.place _ (.finite (q.place n).val))

/-- Field embedding on a path. -/
abbrev PlaceTower.Path.placeMap (q : T.Path p) (F : LField) : F →+* QpBar p :=
  q.emb.toRingHom.comp F.emb

namespace OC

/-- Prime incarnation: maps only, keeping objects definitionally as specified by
the ordinary coordinates. -/
structure PrimeAct (d : Realization s B) (p : Nat.Primes) [(B.prime p).Central] where
  map (A C : Wire s) : Mat A.space C.space (QpBar p) →
    Mor ((B.prime p).atL (d.toData.obj A)) ((B.prime p).atL (d.toData.obj C))

namespace PrimeAct

variable {d : Realization s B} [(B.prime p).Central] [SlopeTensor B.R]

@[instance_reducible]
def inc (I : PrimeAct d p) : Incarnation s (B.prime p).L (QpBar p) where
  atom := d.atom
  map := I.map

/-- Rendering matches after tensoring with one scalar (uniform for the whole field
at the evaluation); no conditions at other sectors are required. -/
structure Law (I : PrimeAct d p) (T : PlaceTower) : Prop where
  inc : I.inc.Law Mat.Small
  bound (A C M) : Mat.Small M → ∀ c, M.AtMost c →
    (B.prime p).HasBound (I.map A C M) c
  small {F : LField} {X Y : Space s} (M : Mat X Y F) (q : T.Path p) :
    M.Admissible → (M.map (q.placeMap _)).Small
  agreement (q : T.Path p) (e : (B.prime p).Eval) (h : q.Picked e) (F : LField) :
    ∃ a, e.Seeks a ∧ ∀ A C M, Mat.Admissible M →
      a ⊗ₐ I.map A C (M.map (q.placeMap F)) =
      a ⊗ₐ Rendering.showArrow (B.prime p).atL _ _ (d.map A C M)

end PrimeAct

class HavePrimeAct : Prop where
  exists_prime {B : Base} [B.Regular] [Full B.R] [SlopeTensor B.R] {s : Scale}
    (d : Realization s B) (T : PlaceTower) (p : Nat.Primes) [(B.prime p).Central] :
    ∃ I : PrimeAct d p, I.Law T
  lands {B : Base} [B.Regular] [Full B.R] {s : Scale} (d : Realization s B) (F : LField) :
    d.toData.Lands (Set.range B.prime) F

end OC
end OAI.NumberTheory.Langlands
