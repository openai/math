module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew

/-!
# Coincident pools
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open DG Filter Topology

variable {I : Type} {U : UFrame I}

namespace BUP

variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
  {G : Type*} [AddCommGroup G] [TopologicalSpace G]

theorem take_congr {x y : ∀ i, (C i).Obj → G}
    (h : ∀ᶠ i in U.f, x i = y i) :
    K.take x = K.take y := by
  apply congrArg Classical.epsilon
  funext p
  exact propext (and_congr_right fun _ => forall_congr' fun X => tendsto_congr'
    (h.mono fun _ h => congrFun h _))

end BUP
namespace LatticeModifications.Lab.Venue

variable {ι : Type} {L : Lab ι} {V : I → Venue L}

theorem pool_congr {x y : ∀ i, (V i).C.Obj → ℂ}
    (h : ∀ᶠ i in U.f, x i = y i) :
    pool U V x = pool U V y :=
  BUP.take_congr _ h

end LatticeModifications.Lab.Venue
end OAI.NumberTheory.Langlands
