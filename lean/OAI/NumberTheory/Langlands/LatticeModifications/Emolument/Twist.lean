module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shop

/-!
# Twists

Full display. Markers act by equivalences.
Restricting to packets we can even identify all the marker actions
with a strict action on the packet gallery. See `Flow`, `Wind`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

set_option backward.isDefEq.lazyProjDelta false

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj


open PIT

class RotationLaw : Prop extends ReliefLaw, PushLaw where
  faithful {ι : Type} (S : Test ι) (C : DGCat.{0}) [Stable C] : (restrict S C).Faithful
  full {ι : Type} (S : Test ι) (C : DGCat.{0}) [Stable C] : (restrict S C).Full
  smooth {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι) : Smooth e

open Teller Wall Counter.Covenant

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {b : Berth M D Q} {o n}

attribute [local instance] RotationLaw.full RotationLaw.faithful

theorem Shop.twist [RotationLaw] (s : Shop b o n) (C : DGCat.{0}) [Stable C] (d : Q.E) :
    ((b.relief d).mark C).h.IsEquivalence := by
  rw [s.relief]
  exact marker_equivalence ..

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
