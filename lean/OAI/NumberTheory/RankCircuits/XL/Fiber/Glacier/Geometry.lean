module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-- Connected geometry goals (see Shelf for fields). -/
class Geometry : Prop where
  holds : ∀ (p q : Primes), p ≠ q →
    ∃ (R C : AddSubgroup (Analytic.V p)) (b : ℕ), Glacier.Shelf q R C b
