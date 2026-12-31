module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageUltra
import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.RelaxStage
import OAI.NumberTheory.Langlands.LMS.LimitSolar
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.BT.Limit.LimitGeometry
import OAI.NumberTheory.Langlands.BTMetric.Projection

/-! # Discharge HaveUltra -/

namespace OAI.NumberTheory.Langlands.LMS.Stage

universe u v

public theorem haveUltra : HaveUltra.{u, v} := by
  let _ := jTheory.{u}
  let _ := vLimitTheory.{u}
  constructor
  intro ι U _ C _ _ D _ _ V n R S
  obtain ⟨G, ⟨gen⟩⟩ := VLimitTheory.exists_vlimit R (fun i => (S i).G)
  let P : LimitBase R S := ⟨G, gen⟩
  have aux (v : V) : Nonempty (P.LocalLimit v) := by
    obtain ⟨L, ⟨f⟩⟩ := VLimitTheory.exists_vlimit R (fun i => (S i).L v)
    exact ⟨{
      L := L
      r := P.gen.solar f (fun i => (S i).R v)
      loc := f
      solar := P.gen.rep_solar f _
      conv hx hy := P.gen.tendsto_J f _ hx hy.rep
    }⟩
  let _ := P.gen.cone
  let _ := P.gen.pure
  refine P.build (fun v => (aux v).some) ?_ ?_
  · intro a A ha x X hx s _
    exact hx.rep.dilate s
  · intro i A x y z
    exact BTMetric.pairing_supermod_right x y z

end OAI.NumberTheory.Langlands.LMS.Stage
