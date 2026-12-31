module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs

/-!
# Generic register source
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight
open EN ProbabilityTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}

structure Recorder (S : LMS.Stage C n) (ρ : ℝ) where
  reg : SGFun finiteKit.groupoid (Row.core C)
  gen : Geo finiteKit
  [cone : IsCone gen]
  rate_nonneg : 0 ≤ ρ
  rate (A) : gen.rate A = ρ * logCard A
  lift : LiftGeo gen S.G reg
  isometric : lift.Isometric
  gaussian {A} (x : State gen A) :
    displacement 0 (lift.map x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal
  degree_anchor (A t) : S.ht.d (lift.map (anchor gen A t)) = 0

attribute [instance] Recorder.cone

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
