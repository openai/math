module

public import OAI.NumberTheory.Langlands.FlowRep.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp

/-!
# Frequency atoms count intertwiners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands


open FlowRep HilbRep Complex

variable {K : Type*} [Group K] [TopologicalSpace K]

set_option backward.isDefEq.respectTransparency.types false in
private theorem twist_mode (p : TimeMode K) (t : ℝ) :
    twist p.rep (-t) = TimeMode.rep ⟨p.1,p.2 + t⟩ := by
  apply congrArg FRep.of
  ext z x
  change timeChar (-t) z.1 • p.act z x = TimeMode.act ⟨p.1,p.2 + t⟩ z x
  rw [TimeMode.act_apply, TimeMode.act_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_smul, ← timeChar_add_apply]
  exact congrArg (fun r ↦ timeChar r z.1 • p.1.act z.2 x) (neg_add_rev p.2 t).symm

variable [MeasurableSpace K] [Wave K]
  (H : HilbRep (TimeGroup K)) [Realizes H]

theorem modeMass (p : TimeMode K) :
    Mass (p.rep.ρ.IntertwiningMap H.rep) (freq p.1 {p.2}) := by
  let D := decomp H
  have hu : H.Unitary := Realizes.unitary
  have := D.finiteDimensional_mode hu p
  change Mass (H.From p.urep) _
  exact ⟨finiteDimensional_from, by rw [D.finrank_from hu p]; exact (freq_eq_mult H p).symm⟩

theorem modeMass_twist (p : TimeMode K) (t : ℝ) :
    Mass (p.rep.ρ.IntertwiningMap (H.timeTwist (I*t)).rep) (freq p.1 {p.2+t}) := by
  refine Mass.of_equiv ?_ (moveTwist H t p.rep)
  rw [twist_mode]
  exact modeMass H ⟨p.1,p.2+t⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
