module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TGeneric
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.Galois

/-!
# Detecting eigenforms by Galois subrepresentations

An irreducible two-dimensional occurrence in the H¹ of a modular
curve implies modularity in weight two (away-from-p good-prime formulation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith LLC
open scoped CScalar
open Nat (Primes)
open Matrix

class DelExtract : Prop where
  detect (p : Primes) (m : Lvl) (α : GR GQ ℂ) (ha : α.AbsIrr)
    (L : (Fin 2 → ℂ) →ₗ[ℂ] (etOne p (X m)).CX) (hn : L ≠ 0)
    (hc : ∀ σ v, galOneC p (X m) σ (L v) = L ((α σ).val *ᵥ v)) :
    ∃ f : NF 0, ∀ q ≠ p, f.Good q →
      f.T q = α.tr (FrobQ q) ∧ (α.det (FrobQ q)).val = q * f.S q

end OAI.NumberTheory.Transcendence.Modularity
