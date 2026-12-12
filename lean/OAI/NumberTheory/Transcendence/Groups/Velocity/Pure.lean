module

public import OAI.NumberTheory.Transcendence.Groups.Velocity.Weight
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

/-! Pure-weight velocities. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
variable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} {w : ℤ}

lemma PureWeight.wtInf (hw : X.PureWeight h w) (he : X.Exhausts h) :
    X.wtInf h = (w : ℂ) • 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [smul_mulVec,one_mulVec]
  exact wt_inf_act he (fun z => pureWeight_iff_mulVec.mp hw z v)

lemma PureWeight.euler (hw : X.PureWeight h w) (he : X.Exhausts h) {D : CDer}
    (hD : X.velocity D = X.wtInf h) (i j : n) :
    D (X.P i j) = w * X.P i j := by
  change X.P.val.map D i j = _
  rw [← X.P_mul_velocity, hD, hw.wtInf he, mul_smul_comm, mul_one]
  rfl

end OAI.NumberTheory.Transcendence.Groups.RSys
