module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Lifted
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling.Counting

/-! Sibling gives a legal extension of installed edges. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke
open PIT Emission Supply Filter Bonus
open _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}

theorem legalSibling (z : P.Sibling m e) {b} (v : P.bill.Production P.F.cone b) (h : e.Accounted) :
    Legal P m (fun f => z.arrow f) := by
  have t := z.counts v h
  refine legal P m h (fun d d' ht => t.old d d' ht) (fun f g w => t.comp f g w) ?_
  intro x y w f d n iso hv
  exact (z.aligned f d n iso hv).1.out


end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
