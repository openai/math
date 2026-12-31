module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Gatekeeper
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.AmbiClosure

/-! # Gate at the generic reservoir -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Filter Wall Reservoir
open scoped AG.Concrete Concrete

universe u

theorem gate :
    ∀ᶠ r in wellspring.full,
      ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
        (l : S.Scope p), Ingress.Gate.{u} (r.citrus.emblem l) := by
  filter_upwards [radiant, ambi] with r hm ha F _ _ S p l
  exact Ingress.gate hm.toShines ha l

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
