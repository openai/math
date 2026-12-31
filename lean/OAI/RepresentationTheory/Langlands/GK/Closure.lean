module

public import OAI.RepresentationTheory.Langlands.GK.API
import OAI.RepresentationTheory.Langlands.GK.GL
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.OuterIrred
import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible
import OAI.NumberTheory.Langlands.MGL.Bruhat
import OAI.NumberTheory.Langlands.MGL.Diagram
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
import OAI.Topology.Langlands.TotallyDisconnected
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

public section

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

open MGL

theorem theory : Theory := by
  apply proveTheory
  · intro K _ _ _ n
    have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    constructor
    · intro A θ h hi ha
      let e : MGL n K ≃ₜ MGL n K := ⟨⟨θ,θ,h,h⟩,map_continuous θ,map_continuous θ⟩
      exact ⟨hi.pull h.surjective, ha.pull e.isOpenMap⟩
    · exact fun _ _ hi hj ha hb => ⟨hi.outer hj, ha.outer hb⟩
    · intro A hi ha
      refine ⟨?_, ha.dual⟩
      refine A.dual.irred_iff.mpr ⟨A.nontrivial_dual_iff.mpr hi.nontrivial, fun S => ?_⟩
      by_cases h : S.incl.dual = 0
      · left
        rw [← S.range_incl, S.incl.range_eq_bot, ← SmRep.Hom.dual_eq_iff, h]
        exact (map_zero (SmRep.Hom.dualLinear _ _)).symm
      · right
        rw [← S.range_incl, S.incl.range_eq_top, ← S.incl.dual_injective_iff]
        exact (ha.bidualIso.irred_iff.mp hi).injective h
    · exact fun _ hi _ L => hi.scalarEnd.apply L.toHom
  · intro K _ _ _ n
    constructor
    · intro x
      obtain ⟨a,ha,p,d,b,hb,rfl⟩ := bruhat x
      exact ⟨a,ha,b,hb,p,d,by rw [mul_assoc a]⟩
    · exact fun _ _ h => root_mem_unip h
    · exact fun _ _ h => simpleSum_root h.ne
    · intro p d i j h z
      rw [mul_assoc (weyl K p), diag_mul_root, ← mul_assoc (weyl K p), weyl_mul_root,
        Units.val_div_eq_div_val, mul_assoc]
    · intro x hx
      rw [show long n K * transpose x * (long n K)⁻¹ = diagram x⁻¹ by
        rw [diagram_apply, map_inv, inv_long]
        change _ = _ * (transpose x)⁻¹⁻¹ * _
        rw [inv_inv]]
      have hx' := (unip n K).inv_mem hx
      exact ⟨(diagram_mem_unip _).mpr hx', by rw [simpleSum_diagram hx', simpleSum_inv hx, neg_neg]⟩

end OAI.RepresentationTheory.Langlands.GK
