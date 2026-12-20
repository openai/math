module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-- Local geometry test goals, on adelic Kummer classes. -/
class Spec : Prop where
  holds : ∀ (p q : Primes), p ≠ q → ∃ b, Case q (Sect (Analytic.V p)) b
