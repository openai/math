module

public import OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.Shared.LinearDisjoint

/-!
# Intersection of tensor subcategories: common periods

Interfaces for the intersection theorem of paper 1, including the
arithmetic variant (here: any K). We follow that paper's conventions
including *full* tensor subcategories; thus determined by the objects,
so a predicate, with `TensorClosed` giving all the closure properties.

`Pred.Intersect` records the conclusions for two tensor subcategories.
`Pred.HasIntersection` records the conclusion in a given ambient
tensor category. `IntersectionTheory` is the general (abstract systems)
assembler statement. Instantiations for **actual geometric** categories:
see paper-specific files.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}

namespace Pred

/-- Conclusions of `thm:K-intersection`.

The combination of `ring_ld` (the tensor product is the compositum)
and `ring_sup` states exactly that multiplication induces an isomorphism
onto the period ring of the generated category.

Likewise `field_ld` says multiplication induces an injection on the
field tensor product over the intersection category's field.
-/
structure Intersect (p q : Pred K I) : Prop where
  ring_sup : periodRing p ⊔ periodRing q = periodRing (Generate (p ⊔ q))
  ring_inf : periodRing p ⊓ periodRing q = periodRing (p ⊓ q)
  ring_ld : Subalgebra.LinearDisjointOver (periodRing (p ⊓ q)) (periodRing p) (periodRing q)
  field_sup : periodField p ⊔ periodField q = periodField (Generate (p ⊔ q))
  field_inf : periodField p ⊓ periodField q = periodField (p ⊓ q)
  field_ld : IntermediateField.LinearDisjointOver (periodField (p ⊓ q)) (periodField p)
      (periodField q)
  singly : p.SinglyGenerated ∨ q.SinglyGenerated → SinglyGenerated (p ⊓ q)

/-- Intersection theorem conclusion, plus the regularity assertion. -/
structure HasIntersection (p : Pred K I) : Prop where
  tensor_closed : p.TensorClosed
  intersect {q r : Pred K I} : q.TensorClosed → r.TensorClosed →
    q ≤ p → r ≤ p → Intersect q r
  contract {q : Pred K I} : q.TensorClosed → q ≤ p →
    periodRing p ⊓ (periodField q).toSubalgebra = periodRing q

/-- A tensor category for which the comparisons are generic. -/
structure GenericCategory (p : Pred K I) : Prop extends p.TensorClosed where
  generic ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ : p X → X.Generic

end Pred

/-- Assembly interface for the general theory. -/
class IntersectionTheory : Prop where
  has {K : IntermediateField ℚ ℂ} {I : Type u} {p : Pred K I} :
    p.GenericCategory → p.HasIntersection

theorem Pred.GenericCategory.hasIntersection {p : Pred K I} [IntersectionTheory.{u}]
    (h : p.GenericCategory) : p.HasIntersection :=
  IntersectionTheory.has h

end OAI.NumberTheory.Transcendence.Groups.RSys
