module

public import OAI.NumberTheory.Transcendence.Arith.LocalTate.Base
import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Cup

/-!
# Residual pairing input
-/

namespace OAI.NumberTheory.Transcendence.Arith.LocalTate
open Local LocalCoh Representation

public theorem Residual.assemblyStep : Residual where
  atG {p} _ G hG hw := by
    let b : Base p G := ⟨G.subtype,hG.isOpenEmbedding_subtypeVal⟩
    let μ := trivR (ZMod p) G
    have t : b.T = μ := by
      refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
      change PadicInt.toZMod (cyc p g).val * x = x
      rw [hw _ g.prop,one_mul]
    have e : chars G = Z μ := by
      refine Submodule.ext fun x => and_congr
        (IsLocallyConstant.iff_continuous _).symm (forall_congr' fun g => forall_congr' fun h => ?_)
      rw [add_comm]
      rfl
    constructor
    · rw [e, ← t]
      infer_instance
    · rw [e, ← t, b.dim_Z]
      simp [Base.deg,b]
    · obtain ⟨L,hL⟩ := b.pair t
      obtain ⟨f,hf⟩ := (L.comp (cls μ)).exists_extend
      have test (z : Z2 μ) : f z.val = L (cls μ z) := DFunLike.congr_fun hf z
      refine ⟨f,?_,?_⟩
      · intro x hx
        have hx := (IsLocallyConstant.iff_continuous _).mpr hx
        let z : Z2 μ := ⟨d μ x,d_mem (by rw [← t]; exact b.lc_T) hx⟩
        change f z.val = 0
        rw [test, (cls_eq_zero z).mpr ⟨x,hx,rfl⟩,map_zero]
      · rw [e]
        intro x hx h
        refine congrArg Subtype.val (hL ⟨x,hx⟩ fun y => ?_)
        change L (cls μ (cu μ ⟨x,hx⟩ y)) = 0
        rw [← test, show (cu μ ⟨x,hx⟩ y).val = fun g j => x g * y.val j from
          funext fun _ => funext fun _ => mul_comm ..]
        exact h y.val y.prop
    · rw [e,← t]
      exact fun x hx => b.lift ⟨x,hx⟩

end OAI.NumberTheory.Transcendence.Arith.LocalTate
