module

public import OAI.Yamabe.Monopole.AdjointPolarization
public import OAI.Yamabe.Polarization.ConjugacyHomotopy
public import OAI.Yamabe.Monopole.GaugeAd
import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

/-!
On each simple factor, left and right quaternionic multiplication provide a contraction of
the lifted orbit of the reference adjoint complex structure.
-/

namespace OAI

noncomputable section

namespace Yamabe.Monopole.GaugeAlgebra.Polar
open Manifolds Polarization.OrbitHomotopy
open scoped Quaternion RealInnerProductSpace Yamabe.NormedInstances

local notation "End" => GaugeAlgebra →L[ℝ] GaugeAlgebra
local notation "EndQ" => ℍ →L[ℝ] ℍ

private def oppositeCartan : End := family (-qi)

private theorem homotopy_oppositeCartan : Homotopic ∅
    (fun _ : CoveringGaugeGroup => referenceStructure) (fun _ => oppositeCartan) := by
  let j : ℍ := ⟨0, 0, 1, 0⟩
  have hi : CompatibleStructure ∅ qi := ⟨by rw [pow_two, qi_sq], by simp⟩
  have hj : CompatibleStructure ∅ j := ⟨by ext <;> simp [pow_two, j], by simp⟩
  have hn : CompatibleStructure ∅ (-qi) := ⟨by rw [neg_sq, hi.1], by simp⟩
  have h : Homotopic ∅ (fun _ : CoveringGaugeGroup => qi) (fun _ => -qi) :=
    (Homotopic.arc hi hj (by ext <;> simp [qi, j])).trans
      (Homotopic.arc hj hn (by ext <;> simp [qi, j]))
  obtain ⟨f, sf, gf, e0, e1⟩ := h
  refine ⟨fun p => family (f p), ?_, ?_, by simp [e0, referenceStructure_def], by simp [e1, oppositeCartan]⟩
  · exact (smooth_const.clm_comp ((sf.clm _).clm_comp smooth_const)).add smooth_const
  · exact fun p => ⟨family_sq _ (by rw [← pow_two, (gf p).1]), by simp⟩

/-! ## The quaternionic summand -/

variable (r : Fin 3)

private def nodeProjection : GaugeAlgebra →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun x := ↑(referenceStructure x (.inl (r, 0))) + ImaginaryQuaternion.quat (pr r x)
  map_add' := by intros; simp [add_add_add_comm]
  map_smul' := by intros; simp [smul_add, Quaternion.coe_mul_eq_smul]
}

private theorem nodeProjection_def (x : GaugeAlgebra) :
    nodeProjection r x = ↑(referenceStructure x (.inl (r, 0))) + ImaginaryQuaternion.quat (pr r x) := rfl

private theorem nodeProjection_J0 (x : GaugeAlgebra) : nodeProjection r
    (referenceStructure x) = qi * nodeProjection r x := by
  ext <;> simp [nodeProjection_def, referenceStructure_referenceStructure, referenceStructure_X, referenceStructure_Y, qi]

private theorem nodeProjection_oppositeCartan (x : GaugeAlgebra) : nodeProjection r
    (oppositeCartan x) = nodeProjection r x * (-qi) := by
  have e (i : Fin 3) : oppositeCartan x (.inl (i, 0)) = -referenceStructure x (.inl (i, 0)) := by
    rw [oppositeCartan, family_Z, referenceStructure_def, family_Z, neg_mul]
    fin_cases i <;> rfl
  have d : referenceStructure (oppositeCartan x) (.inl (r, 0)) = x (.inl (r, 0)) := by
    rw [referenceStructure_def, family_Z, oppositeCartan, cartanCoordinates_family, ← mul_assoc, mul_neg, qi_sq, neg_neg, one_mul,
      cartanCoordinates_def]
    fin_cases r <;> rfl
  rw [nodeProjection_def, d]
  ext
  · simp [qi, nodeProjection_def]
  · simp [qi, nodeProjection_def, e]
  · simp [qi, nodeProjection_def, oppositeCartan, family_Y]
  · simp [qi, nodeProjection_def, oppositeCartan, family_X]

private theorem nodeProjection_incl (v : ImaginaryQuaternion) : nodeProjection r
    (incl r v) = ImaginaryQuaternion.quat v := by
  fin_cases r <;> simp [nodeProjection_def, referenceStructure_Z]

private def nodeInclusion : ℍ →L[ℝ] GaugeAlgebra := LinearMap.toContinuousLinearMap {
  toFun q := incl r (ImaginaryQuaternion.im q) - q.re • referenceStructure (basis (.inl (r, 0)))
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_sub, smul_smul]
}

private theorem nodeInclusion_def (q : ℍ) :
    nodeInclusion r q = incl r (ImaginaryQuaternion.im q) - q.re • referenceStructure (basis (.inl (r, 0))) := rfl

private theorem nodeProjection_nodeInclusion (q : ℍ) : nodeProjection r (nodeInclusion r q) = q := by
  have z : nodeProjection r (basis (.inl (r, 0))) = qi := by
    rw [basis_inl, nodeProjection_incl]
    ext <;> simp [qi]
  rw [nodeInclusion_def, map_sub, nodeProjection_incl, map_smul, nodeProjection_J0, z, qi_sq, ImaginaryQuaternion.quat_im]
  ext <;> simp

private theorem nodeInclusion_quat (v : ImaginaryQuaternion) : nodeInclusion r
    (ImaginaryQuaternion.quat v) = incl r v := by simp [nodeInclusion_def]

private theorem inner_nodeInclusion (q : ℍ) (x : GaugeAlgebra) :
    ⟪nodeInclusion r q, x⟫ = ⟪q, nodeProjection r x⟫ := by
  rw [nodeInclusion_def, inner_sub_left, inner_incl_left, real_inner_smul_left, referenceStructure_skew, inner_basis_left]
  simp [ImaginaryQuaternion.inner_def, Fin.sum_univ_three, nodeProjection_def, Quaternion.inner_def]
  ring

private theorem J0_nodeInclusion (q : ℍ) : referenceStructure
    (nodeInclusion r q) = nodeInclusion r (qi * q) := by
  apply ext_inner_right ℝ
  intro x
  rw [referenceStructure_skew, inner_nodeInclusion, inner_nodeInclusion, nodeProjection_J0, mul_skew_left qi star_qi]

private theorem oppositeCartan_nodeInclusion (q : ℍ) : oppositeCartan
    (nodeInclusion r q) = nodeInclusion r (q * (-qi)) := by
  have h : star (-qi) = -(-qi) := by rw [star_neg, star_qi]
  have sk (x y : GaugeAlgebra) : ⟪oppositeCartan x, y⟫ = -⟪x, oppositeCartan y⟫ := family_skew _ h x y
  apply ext_inner_right ℝ
  intro x
  rw [sk, inner_nodeInclusion, inner_nodeInclusion, nodeProjection_oppositeCartan, mul_skew_right _ h]

/-! ## Split the node action -/

private def extendOnNode (f : EndQ) : End := 1 + nodeInclusion r ∘L (f - 1) ∘L nodeProjection r

private theorem extendOnNode_apply (f : EndQ) (x : GaugeAlgebra) :
    extendOnNode r f x = x + nodeInclusion r (f (nodeProjection r x) - nodeProjection r x) := rfl

private theorem nodeProjection_extendOnNode (f : EndQ) (x : GaugeAlgebra) :
    nodeProjection r (extendOnNode r f x) = f (nodeProjection r x) := by
  rw [extendOnNode_apply, map_add, nodeProjection_nodeInclusion, add_sub_cancel]

/-- Extend by identity. -/
private def extendQ : EndQ →* End where
  toFun := extendOnNode r
  map_one' := by ext x : 1; simp [extendOnNode_apply]
  map_mul' f g := by
    ext x : 1
    change extendOnNode _ _ _ = extendOnNode _ _ (extendOnNode _ _ _)
    rw [extendOnNode_apply, extendOnNode_apply r f, nodeProjection_extendOnNode, extendOnNode_apply]
    simp only [mul_apply_eq_comp, map_sub]
    abel

private theorem smooth_extendQ : Smooth ⊤ (extendQ r) :=
  smooth_const.add (smooth_const.clm_comp ((smooth_id.sub smooth_const).clm_comp smooth_const))

private theorem extendQ_apply (f : EndQ) (x : GaugeAlgebra) :
    extendQ r f x = x + nodeInclusion r (f (nodeProjection r x) - nodeProjection r x) := rfl

private def leftQ : Sp1 →* EndQ where
  toFun g := ContinuousLinearMap.mul ℝ ℍ g
  map_one' := ContinuousLinearMap.ext fun _ => one_mul _
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => mul_assoc _ _ _

private theorem leftQ_apply (g : Sp1) (q : ℍ) : leftQ g q = (g : ℍ) * q := rfl

private theorem smooth_leftQ : Smooth ⊤ leftQ :=
  Sp1.smooth_coe.clm (ContinuousLinearMap.mul ℝ ℍ)

private def rightQ : Sp1 →* EndQ where
  toFun g := (ContinuousLinearMap.mul ℝ ℍ).flip (g⁻¹ : Sp1)
  map_one' := by rw [inv_one]; exact ContinuousLinearMap.ext fun _ => mul_one _
  map_mul' g h := by
    rw [mul_inv_rev]
    exact ContinuousLinearMap.ext fun _ => (mul_assoc _ _ _).symm

private theorem rightQ_apply (g : Sp1) (q : ℍ) :
    rightQ g q = q * star (g : ℍ) := by rw [← Sp1.coe_inv]; rfl

private theorem smooth_rightQ : Smooth ⊤ rightQ :=
  (Sp1.smooth_coe.comp SmoothGroup.smooth_inv).clm (ContinuousLinearMap.mul ℝ ℍ).flip

private theorem commute_left (g : Sp1) : Commute (extendQ r (leftQ g)) oppositeCartan := by
  refine ContinuousLinearMap.ext fun x => ?_
  change extendQ r _ (oppositeCartan x) = oppositeCartan (extendQ r _ x)
  rw [extendQ_apply, extendQ_apply, map_add oppositeCartan, nodeProjection_oppositeCartan, oppositeCartan_nodeInclusion, sub_mul,
    leftQ_apply, leftQ_apply, mul_assoc]

private theorem commute_right (g : Sp1) : Commute (extendQ r (rightQ g)) referenceStructure := by
  refine ContinuousLinearMap.ext fun x => ?_
  change extendQ r _ (referenceStructure x) = referenceStructure (extendQ r _ x)
  rw [extendQ_apply, extendQ_apply, map_add referenceStructure, nodeProjection_J0, J0_nodeInclusion, mul_sub,
    rightQ_apply, rightQ_apply, mul_assoc]

/-- Adjoint action as units. -/
@[expose] public def adjointAction : CoveringGaugeGroup →* Endˣ :=
  (ContinuousLinearEquiv.unitsEquiv ℝ GaugeAlgebra).symm.toMonoidHom.comp CoveringGaugeGroup.ad.toMonoidHom

private theorem factor_node_action (g : Sp1) :
    (adjointAction (CoveringGaugeGroup.incl r g) : End) = extendQ r (leftQ g) * extendQ r (rightQ g) := by
  rw [← map_mul]
  refine ContinuousLinearMap.ext fun x => ?_
  have e :
      (leftQ g * rightQ g) (nodeProjection r x) - nodeProjection r x =
      ImaginaryQuaternion.quat (Sp1.ad g (pr r x) - pr r x) := by
    rw [mul_apply_eq_comp, rightQ_apply, leftQ_apply, ← mul_assoc, nodeProjection_def,
      mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, Sp1.mul_star, mul_one,
      add_sub_add_left_eq_sub, map_sub, Sp1.quat_ad]
  change CoveringGaugeGroup.ad (CoveringGaugeGroup.incl r g) x = _
  rw [extendQ_apply, e, nodeInclusion_quat]
  apply ext_pr
  · intro j
    rw [CoveringGaugeGroup.pr_ad, CoveringGaugeGroup.pr_incl, map_add, pr_incl]
    by_cases hj : j = r
    · simp [hj]
    · rw [ite_eq_right hj, map_one, ite_eq_right hj, add_zero]
      rfl
  · simp

private def nodeAt (g : CoveringGaugeGroup) : CoveringGaugeGroup :=
    CoveringGaugeGroup.incl r (CoveringGaugeGroup.pr r g)

private theorem node_preserves_class : PreservesHomotopyClass ∅ referenceStructure
    (adjointAction ∘ nodeAt r) := by
  let L := ((extendQ r).comp leftQ).toHomUnits ∘ CoveringGaugeGroup.pr r
  let R := ((extendQ r).comp rightQ).toHomUnits ∘ CoveringGaugeGroup.pr r
  rw [show adjointAction ∘ nodeAt r = L * R from funext fun _ => Units.ext (factor_node_action r _)]
  apply PreservesHomotopyClass.mul
  · exact PreservesHomotopyClass.of_path homotopy_oppositeCartan
      (smooth_units_iff.mpr ((smooth_extendQ r).comp (smooth_leftQ.comp (CoveringGaugeGroup.smooth_pr r))))
      (by simp) (fun _ => commute_left r _)
  · exact PreservesHomotopyClass.of_path (Homotopic.const ⟨referenceStructure_sq, by simp⟩)
      (smooth_units_iff.mpr ((smooth_extendQ r).comp (smooth_rightQ.comp (CoveringGaugeGroup.smooth_pr r))))
      (by simp) (fun _ => commute_right r _)

public theorem adjoint_preserves_class :
    PreservesHomotopyClass ∅ referenceStructure adjointAction := by
  have circ (z : Circle) : adjointAction (CoveringGaugeGroup.circle z) = 1 := by
    change (ContinuousLinearEquiv.unitsEquiv ℝ GaugeAlgebra).symm (CoveringGaugeGroup.ad (CoveringGaugeGroup.circle z)) = _
    rw [CoveringGaugeGroup.ad_circle, map_one]
  have fac (g : CoveringGaugeGroup) :
      g = nodeAt 0 g * nodeAt 1 g * nodeAt 2 g * CoveringGaugeGroup.circle (CoveringGaugeGroup.last g) := by
    apply CoveringGaugeGroup.ext
    · intro i
      fin_cases i <;> simp [nodeAt]
    · simp [nodeAt]
  have e : ⇑adjointAction = (adjointAction ∘ nodeAt 0) * (adjointAction ∘ nodeAt 1) * (adjointAction ∘ nodeAt 2) := by
    funext g
    exact (congrArg adjointAction (fac g)).trans (by simp [circ])
  rw [e]
  exact ((node_preserves_class _).mul (node_preserves_class _)).mul (node_preserves_class _)

end Yamabe.Monopole.GaugeAlgebra.Polar

end

end OAI
