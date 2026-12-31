module

public import OAI.NumberTheory.Langlands.PrimeAct
public import OAI.NumberTheory.Langlands.OC.Local
public import OAI.NumberTheory.Langlands.PlaceTowerComp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL

/-!
Exact sector agreement for PrimeAct: interface.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace PrimeAct

/-- The sector at a finite tower level. -/
abbrev sector (B : Base) (T : PlaceTower) (p : Nat.Primes) (n) (v : AbovePrime (T.K n) p) :=
  B.place _ (.finite v.val)

variable {B : Base} {s : Scale} {p : Nat.Primes} [(B.prime p).Central]
    {r : Realization s B} (I : PrimeAct r p) (T : PlaceTower)
    [∀ n v, (sector B T p n v).Central]

structure SectorMatch : Prop where
  localExact (n) (v : AbovePrime (T.K n) p) (A C : Wire s)
      (M : Mat A.space C.space (Place.finite v.val).Comp) :
    M.Tame →
    (M.map (T.castComp _ v)).Small ∧
    (B.prime p).resL (sector B T p n v) (I.map A C (M.map (T.castComp _ v))) =
      r.loc (.finite v.val) A C M
  globalExact (n) (v : AbovePrime (T.K n) p) (A C : Wire s)
      (M : Mat A.space C.space (T.K n)) :
    M.Admissible →
    (M.map (T.emb p n v).toRingHom).Small ∧
    (B.prime p).resL (sector B T p n v) (I.map A C (M.map (T.emb p n v).toRingHom)) =
      Arith.Rendering.showArrow (sector B T p n v).atL _ _ (r.map A C M)
  scalarExact (n) (v : AbovePrime (T.K n) p) (x : T.K n) :
    (B.prime p).resL (sector B T p n v)
      (I.map .one .one (.scalar (fun _ => T.emb p n v x))) =
      Arith.Rendering.read (sector B T p n v).atL B.R.unit B.R.unit
        (B.scalar ((T.K n).emb x))

end PrimeAct

class HavePrimeSector : Prop where
  exists_prime {B : Base} [B.Regular] [B.R.GroupingKit] [B.R.Full] [B.R.SlopeTensor]
    {s : Scale} (r : Realization s B) (T : PlaceTower) (p : Nat.Primes)
    [(B.prime p).Central] [∀ n v, (PrimeAct.sector B T p n v).Central] :
    ∃ I : PrimeAct r p, I.Law T ∧ I.SectorMatch T

end OAI.NumberTheory.Langlands.OC
