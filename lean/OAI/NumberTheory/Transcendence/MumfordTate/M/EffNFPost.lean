module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView

/-!
# Presenting geometry composed down to ℚ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open Effective Codec

/-- Same Cell and degree, composing structure maps with Spec K → Spec ℚ.
Frame: prefix names with the images of the field generators at that point. -/
def post {K : IntermediateField ℚ ℂ}
    (v : RingView (algebraMap ℚ K)) (A : Object K) : Object ℚ where
  cell := A.cell.map v.postFunctor
  label := A.label
  display := fun i => v.framePost (A.cell.X i)
  degree := A.degree

/-- Compute such generators and presentation. -/
def PostConversion : Prop :=
  Codec.Algorithm (fun x : NFObject => .field x.K ∧ₙ .object .coeff x.obj)
    (fun x => provide fun v => .object .rat (post v x.obj) ∧ₙ
      .vec (.fin v.n) .coeff v.gen)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
