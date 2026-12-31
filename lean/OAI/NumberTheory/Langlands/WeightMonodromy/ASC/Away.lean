module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Twists: same specialization lattices away from exceptional primes

Two bundles are the same at a place, along a specified generic
identification, if they can be compared by maps from a common subbundle,
each inducing isomorphisms on all windows there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open scoped Ac
open ArithmeticIntersections Arith

/-- Bundles agree locally at v, along generic identification e. -/
def SameAt {R : Arith} (v : Place R) (X Y : R.Bundle) (e : IsoA X.gen Y.gen) : Prop :=
  ∃ (S : R.Bundle) (f : Mor S.obj X.obj) (g : Mor S.obj Y.obj),
    (S.map X f).IsIso ∧ (S.map Y g).IsIso ∧
    S.map X f ≫ₐ e.hom = S.map Y g ∧
    (∀ a b, ((v.reduce a b).map f).IsIso) ∧ (∀ a b, ((v.reduce a b).map g).IsIso)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
