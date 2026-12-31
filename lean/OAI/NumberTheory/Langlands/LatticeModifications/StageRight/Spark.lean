module
public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.StorageCountable
public import OAI.NumberTheory.Langlands.Stock.Basic

/-! # Battery comparison requests -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight

open Filter
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {S : Store}

structure Spark (W : Stock A S) (bank : S.Region) (a b : A) where
  arc : S.Region → IsoA (W.F a) (W.F b)
  banked (t) : W.stored.Supports bank (arc t).hom
  fresh (r) : S.Tiny r → ∀ᶠ t in S.tails, W.stored.Supports (bank \ r) (arc t).hom

end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
