module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.BackgroundDefs

namespace OAI

/-! # Pullback and change of frame bundle for equations. -/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe.Monopole.Equation
open Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull an equation along a map of bases. -/
def pullW (f : X → Y) (q : Equation Y) (s : Set X) : Equation X where
  solderForm := Solder.pullWithin f s q.solderForm
  rotationConnection := Connection.pullWithin f s q.rotationConnection
  prescription := q.prescription ∘ f

abbrev pull (f : X → Y) (q : Equation Y) : Equation X := pullW f q Set.univ

/-- Transport an equation along an isomorphism of rotation bundles P→Q. -/
def frameW (P Q : Bundle X SO4) (a : X → SO4) (q : Equation X) (s : Set X) : Equation X where
  solderForm := q.solderForm.rotate a
  rotationConnection := P.gaugeWithin Q a q.rotationConnection s
  prescription x := Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (a x) (q.prescription x)

abbrev frame (P Q : Bundle X SO4) (a : X → SO4) (q : Equation X) : Equation X :=
  frameW P Q a q Set.univ

end Yamabe.Monopole.Equation

end

end

end OAI
