module

public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox
public import OAI.NumberTheory.Langlands.CouplingAttainment

import OAI.NumberTheory.Langlands.Ac.Quiver.Countable
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.LawObservations
import OAI.CategoryTheory.Langlands.BoxAc.LawBox

/-!
# Testing diagrams in a faster-system coefficient category

Ingredient for Paper 4, `pairing`, Situation `pair:system` (first condition).
If M attains and the M-action realizes, a countable quiver diagram
already has an exact realization of its path matrix ranks with external M
coefficients.

An arrow in `BoxAc.cat Q.free M` is an additive test, allowing matrices
with entries sums of paths tensored with coefficient arrows. Our rank
equality is for every such arrow. This includes lengths of objects by identity
tests. The assertion applies to a diagram including the finite case without
any need for a separate extraction of a countable additive subcategory.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster

open CategoryTheory.Langlands

open Law
open scoped Ac

theorem path_matrix {M E : Ac.{0}} [Tensor M] [Abel M] [Measured M] [Abel E] [Measured E]
    (attains : Attains M) {S : ActionA E M} (realizes : S.IsRealizable)
    (Q : Ac.Quiver.{0}) [Countable Q.Vertex] [Countable Q.Edge] (X : Q.cat E) :
    ∃ Y : Q.cat M, ∀ ⦃a b : BoxAc.cat Q.free M⦄ (f : Mor a b),
      (len M).rk ((BoxAc.lift ((tensorBi M).pre (Q.walk Y) (AF.id M))).map f)
      = (len E).rk ((BoxAc.lift (S.toBiAF.pre (Q.walk X) (AF.id M))).map f) := by
  obtain ⟨F, h⟩ := attains.realize (Realizable.pull realizes (Q.walk X))
  let Y := Q.stroke F
  refine ⟨Y, (BoxAc.observe_eq_iff _ _).mp ?_⟩
  change own (Q.walk Y) = S.law.pull (Q.walk X)
  refine Eq.trans ?_ h
  let i : AI (Q.walk Y) F := Q.lineIso (.refl _)
  exact observe_iso i (.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster
