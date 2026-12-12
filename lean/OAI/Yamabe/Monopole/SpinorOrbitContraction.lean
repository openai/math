module

public import OAI.Yamabe.Monopole.SpinorPolarization
public import OAI.Yamabe.Polarization.ConjugacyHomotopy

/-!
Factoring the lifted gauge action at the third simple node gives a contraction of the orbit
of the reference spinor polarization.
-/

namespace OAI

noncomputable section

namespace Yamabe.Monopole.Spinor.Polar
open Manifolds Polarization.OrbitHomotopy
open scoped Quaternion

local notation "End" => Spinor →L[ℝ] Spinor
local notation "S" => Set.range scalar

/-! ## A path switching nodes -/

/-- Anticommuting partner: quaternionic structure times coordinate conjugation. -/
private def weightFlip : End := LinearMap.toContinuousLinearMap {
  toFun v := mk (fun w => jSign w * v w.flip)
  map_add' := by intros; ext w : 1; simp [mul_add]
  map_smul' := by intros; ext w : 1; simp [mul_left_comm]
}

private theorem weightFlip_apply (v : Spinor) (w : Weight) : weightFlip v w = jSign w * v w.flip :=
  mk_apply _ _

private theorem weightFlip_compatible : CompatibleStructure S weightFlip := by
  constructor
  · rw [pow_two]
    ext v w : 2
    change weightFlip (weightFlip v) w = (-v) w
    simp [weightFlip_apply, Weight.flip_flip, ← mul_assoc, jSign_mul_self]
  · rintro _ ⟨q, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    change weightFlip (scalar q v) = scalar q (weightFlip v)
    ext w : 1
    simp [scalar_def, weightFlip_apply]
    ring

private theorem homotopy_weightFlip (d : DiagonalTorus) (h : ∀ w : Weight, (w.char d : ℂ) ^ 2 = -1) :
    Homotopic S (fun _ : CoveringGaugeGroup => diagonal d) (fun _ => weightFlip) := by
  apply Homotopic.arc _ weightFlip_compatible
  · ext v w : 2
    have h' : (w.flip.char d : ℂ) = -(w.char d : ℂ) := by
      rw [Weight.char_flip, MonoidHom.inv_apply, Circle.coe_inv]
      exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, h, neg_neg])
    change diagonal d (weightFlip v) w = (-weightFlip (diagonal d v)) w
    simp [diagonal_apply, weightFlip_apply, h', mul_left_comm]
  · refine ⟨diagonal_sq h, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact rep_comm _ _

private def firstQuarterTurn : DiagonalTorus := ![ci, 1, 1, 1]

private theorem homotopy_firstQuarterTurn : Homotopic S
    (fun _ : CoveringGaugeGroup => referenceStructure) (fun _ => diagonal firstQuarterTurn) := by
  rw [referenceStructure_def]
  refine (homotopy_weightFlip base char_base_sq).trans (homotopy_weightFlip firstQuarterTurn ?_).symm
  intro w
  rcases w with ⟨i, _, _⟩ | ⟨i, _, _⟩ <;> fin_cases i <;>
    simp [Weight.char_apply, Fin.prod_univ_four, Weight.coeff, firstQuarterTurn, ci_coe]

/-! ## Factoring the action -/

private def thirdNode (g : CoveringGaugeGroup) : CoveringGaugeGroup :=
    CoveringGaugeGroup.incl 2 (CoveringGaugeGroup.pr 2 g)

private theorem smooth_thirdNode : Smooth ⊤ thirdNode :=
    (CoveringGaugeGroup.smooth_incl 2).comp (CoveringGaugeGroup.smooth_pr 2)

private theorem commutes_firstQuarterTurn (g : CoveringGaugeGroup) : Commute (thirdNode g)
    (DiagonalTorus.lift firstQuarterTurn) := by
  apply Commute.symm
  apply CoveringGaugeGroup.commute_incl
  rw [DiagonalTorus.pr_lift, show firstQuarterTurn _ = 1 from rfl, map_one]
  exact Commute.one_left _

private theorem commutes_reference (g : CoveringGaugeGroup) : Commute ((thirdNode g)⁻¹ * g)
    (DiagonalTorus.lift base) := by
  apply CoveringGaugeGroup.ext
  · intro r
    fin_cases r <;> simp [base, thirdNode]
  · rw [map_mul, mul_comm, ← map_mul]

private theorem factor_preserves_class {d : DiagonalTorus}
    {f : CoveringGaugeGroup → CoveringGaugeGroup}
    (path : Homotopic S (fun _ : CoveringGaugeGroup => referenceStructure) (fun _ => diagonal d))
    (sf : Smooth ⊤ f) (hc : ∀ g, Commute (f g) (DiagonalTorus.lift d)) :
    PreservesHomotopyClass S referenceStructure (rep ∘ f) := by
  apply PreservesHomotopyClass.of_path path
  · exact smooth_units_iff.mpr ((smooth_cle_iff.mp gaugeLift.smooth).comp sf)
  · rintro g _ ⟨q, rfl⟩
    exact rep_comm (f g) q
  · intro g
    exact ((hc g).map rep).map (Units.coeHom _)

public theorem spinor_preserves_class : PreservesHomotopyClass S referenceStructure rep := by
  let f : CoveringGaugeGroup → CoveringGaugeGroup := fun g => (thirdNode g)⁻¹ * g
  have e : ⇑rep = (rep ∘ thirdNode) * (rep ∘ f) := by
    funext g
    rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply, ← map_mul]
    rw [show thirdNode g * f g = g from mul_inv_cancel_left _ _]
  rw [e]
  refine (factor_preserves_class homotopy_firstQuarterTurn smooth_thirdNode commutes_firstQuarterTurn).mul
    (factor_preserves_class ?_ (smooth_thirdNode.ginv.gmul smooth_id) commutes_reference)
  rw [← referenceStructure_def]
  apply Homotopic.const
  refine ⟨referenceStructure_sq, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact referenceStructure_comm q

end Yamabe.Monopole.Spinor.Polar

end

end OAI
