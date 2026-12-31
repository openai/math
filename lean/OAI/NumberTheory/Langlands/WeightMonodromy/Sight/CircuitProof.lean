module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitAPI.Circuit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roller
public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import OAI.NumberTheory.Langlands.EN.HeatGrade
import OAI.NumberTheory.Langlands.WeightMonodromy.ProbeMove
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbeRead
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbeCut

/-!
Smooth analytic chip motion on probes:
* Static horizontal arrows are good along a harmonic height
  (`Turntable`).
* To prove good motion of a scalar on a cyclic block, enough
  to realize it by image of a good moving shear
  (`ScalarMove`).
* Roller supplies these moving shears from analytics of all
  coefficient projections (`LetterMove`).
* Probes obtained by finite additive operations
  (`ProbeMove`).
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN MT Thread ArithmeticGeometry.Langlands.Adic

public theorem circuitProof [InputAPI] [OpticAPI] [WChip.Theorem] [HeatGrade] [RollerAPI] :
    CircuitAPI where
  partition q _ _ _ k := k.partition q
  chips := by
    intro p _ _ T g _ _ X r
    let := (OpticAPI.base X r).ok
    refine ⟨(makeOptic X).chip, ?_⟩
    intro d q j hj Ω _ _ k t ht
    have mem : (fun i => q.τ i * t) ∈ q.J.h := by
      simp only [mul_comm (q.τ _) t]
      exact q.J.h.smul_mem t q.scale.mem
    let w : Spin q.J.h :=
      ⟨_,mem,fun i => mul_nonneg (q.scale.nonneg i) ht⟩
    exact k.ray_good w j ((makeOptic X).chip _) q.pt (fun a b l =>
      Scroll.cyclic X r j hj ((makeOptic X).realizes _) ht q.scale w
        (fun _ => rfl) (k.read q a b) l)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
