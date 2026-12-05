module

public import OAI.Yamabe.Monopole.Linearization
import OAI.Yamabe.Manifolds.Bundle.Projections
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Yamabe.Manifolds.Alternating.Wedge
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
# Linearity, expansions and differentiation

* The two basic linear operators, Dirac and dPlus.
* Linearity of principal and linearized operators.
* Difference laws for curvature (quadratic) and Dirac (affine in connection).
* Differentiate curvature and Dirac along affine lines to get linW.
* The difference laws give the principal-plus-zeroth-order decomposition
  directly for the nonlinear operator. Differentiate it along lines for the
  linearization.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤] [FiniteDimensional ℝ E]

variable {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {q : Equation X} {s : Set X} {x : X}
  {A : Connection X AdjointGaugeGroup} {a b : X → TangentFiber X →L[ℝ] GaugeAlgebra} {v : X → Spinor}
  {z z' dz dz' : Configuration X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem configuration_A (hz : B.configDifferences.SmoothSectionWithin 1 z s x) :
    ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 z.A s x :=
  SmoothWithin.fst hz

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem configuration_v (hz : B.configDifferences.SmoothSectionWithin 1 z s x) :
    B.positiveSpinors.SmoothSectionWithin 1 z.v s x :=
  SmoothWithin.snd hz

omit [FiniteDimensional ℝ E] in
private theorem Equation.FplusWithin_add_two_aux
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 2 s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) :
    q.FplusWithin B (A + a) s x = q.FplusWithin B A s x + dPlusW B q.solderForm A a s x +
      DualityComponents.plusVia (q.solderForm x) (GaugeAlgebra.curvTerm (a x)) := by
  unfold Equation.FplusWithin Solder.sd
  rw [Bundle.curvatureWithin_add hx hs hB.adjointGaugeBundle hA ha, map_add, map_add]
  rfl

omit [FiniteDimensional ℝ E] in
theorem Equation.FplusWithin_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) :
    q.FplusWithin B (A + a) s x = q.FplusWithin B A s x + dPlusW B q.solderForm A a s x +
      DualityComponents.plusVia (q.solderForm x) (GaugeAlgebra.curvTerm (a x)) :=
  Equation.FplusWithin_add_two_aux hx hs (hB.of_le le_top) hA ha

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem Equation.diracWithin_zero : q.diracWithin B A 0 s = 0 := by
  funext x
  unfold Equation.diracWithin Dirac.operatorWithin
  rw [Bundle.covariantDerivativeWithin_zero, Pi.zero_apply, map_zero]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem Equation.diracWithin_add_two_aux {w : X → Spinor}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (_hB : B.RegularWithin 2 s x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v s x) (hw : B.positiveSpinors.SmoothSectionWithin 1 w s x) :
    q.diracWithin B A (v + w) s x =
      q.diracWithin B A v s x + q.diracWithin B A w s x := by
  unfold Equation.diracWithin Dirac.operatorWithin
  unfold Bundle.positiveSpinors at hv hw
  rw [Bundle.covariantDerivativeWithin_add hx hs hv hw, map_add]

omit [FiniteDimensional ℝ E] in
theorem Equation.diracWithin_add {w : X → Spinor}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v s x) (hw : B.positiveSpinors.SmoothSectionWithin 1 w s x) :
    q.diracWithin B A (v + w) s x =
      q.diracWithin B A v s x + q.diracWithin B A w s x :=
  Equation.diracWithin_add_two_aux hx hs (hB.of_le le_top) hv hw

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem Equation.diracWithin_smul_two_aux
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (_hB : B.RegularWithin 2 s x)
    (_hv : B.positiveSpinors.SmoothSectionWithin 1 v s x) (t : ℝ) :
    q.diracWithin B A (t • v) s x = t • q.diracWithin B A v s x := by
  unfold Equation.diracWithin Dirac.operatorWithin
  rw [Bundle.covariantDerivativeWithin_const_smul hx hs, map_smul]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem Equation.diracWithin_smul
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v s x) (t : ℝ) :
    q.diracWithin B A (t • v) s x = t • q.diracWithin B A v s x :=
  Equation.diracWithin_smul_two_aux hx hs (hB.of_le le_top) hv t

section

open ContinuousLinearMap

/-- Dirac action of a perturbation of the combined connection. -/
private noncomputable def termL (c : E →L[ℝ] E4) :
    ((E →L[ℝ] Lie SO4) × (E →L[ℝ] GaugeAlgebra)) →L[ℝ] Spinor →L[ℝ] Spinor :=
  let action : (E →L[ℝ] Lie SpinGaugeGroup) →L[ℝ] E →L[ℝ] Spinor →L[ℝ] Spinor :=
    compL ℝ E _ _ SpinGaugeGroup.pos.dLie
  let flip : (E →L[ℝ] Spinor →L[ℝ] Spinor) →L[ℝ] Spinor →L[ℝ] E →L[ℝ] Spinor :=
    (flipₗᵢ ℝ E Spinor Spinor).toContinuousLinearEquiv.toContinuousLinearMap
  compL ℝ Spinor _ _ (Dirac.contract Spinor.cliff c) ∘L flip ∘L action ∘L
    (prodL ℝ).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
private theorem termL_eq (c : E →L[ℝ] E4) (α : E →L[ℝ] Lie SO4)
    (a : E →L[ℝ] GaugeAlgebra) (v : Spinor) :
    Spinor.diracTerm c (α.prod a) v = termL c (α,a) v := by
  unfold Spinor.diracTerm
  rw [← Dirac.contract_apply]
  rfl

private noncomputable def termGauge (c : E →L[ℝ] E4) :
    (E →L[ℝ] GaugeAlgebra) →L[ℝ] Spinor →L[ℝ] Spinor :=
  termL c ∘L inr ℝ _ _

end

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem diracWithin_diff (q' : Equation X) (δα : Connection X SO4)
    (hθ : q'.solderForm = q.solderForm) (hα : q'.rotationConnection = q.rotationConnection + δα) :
    q'.diracWithin B (A + a) v s x = q.diracWithin B A v s x +
      termL (q.solderForm x) (δα x, a x) (v x) := by
  have hc : q'.conn (A + a) = q.conn A + joinConn δα a := by
    unfold Equation.conn
    rw [hα]
    funext y
    exact ContinuousLinearMap.ext fun w => rfl
  unfold Equation.diracWithin Dirac.operatorWithin
  rw [hθ, hc, Connection.push_add, Bundle.covariantDerivativeWithin_add_conn, map_add]
  rfl

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem diracWithin_add_conn :
    q.diracWithin B (A + a) v s x = q.diracWithin B A v s x +
      termGauge (q.solderForm x) (a x) (v x) :=
  diracWithin_diff (q := q) q 0 rfl (add_zero _).symm

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem dPlusW_zero : dPlusW B θ A 0 s = 0 := by
  funext x
  unfold dPlusW Solder.sd
  simp only [Pi.zero_apply, Alternating.of1_zero]
  have he : (fun _ => 0 : Form X GaugeAlgebra 1) = 0 := rfl
  rw [he, Bundle.covariantExteriorWithin_zero, map_zero]

omit [FiniteDimensional ℝ E] in
theorem dPlusW_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (_hB : B.RegularWithin ⊤ s x)
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) (hb : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 b s x) :
    dPlusW B θ A (a + b) s x =
      dPlusW B θ A a s x + dPlusW B θ A b s x := by
  unfold dPlusW Solder.sd
  simp only [Pi.add_apply, Alternating.of1_add]
  rw [Bundle.covariantExteriorWithin_add _ _ hx hs ha.alternatingTensors_of1 hb.alternatingTensors_of1, map_add]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem dPlusW_smul_two_aux
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (_hB : B.RegularWithin 2 s x)
    (_ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) (t : ℝ) :
    dPlusW B θ A (t • a) s x = t • dPlusW B θ A a s x := by
  unfold dPlusW Solder.sd
  simp only [Pi.smul_apply, Alternating.of1_smul]
  rw [Bundle.covariantExteriorWithin_const_smul _ _ hx hs t (fun y => Alternating.of1 (a y)), map_smul]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem dPlusW_smul
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) (t : ℝ) :
    dPlusW B θ A (t • a) s x = t • dPlusW B θ A a s x :=
  dPlusW_smul_two_aux hx hs (hB.of_le le_top) ha t

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem linearizationWithin_apply :
    q.linearizationWithin B z dz s x =
      (dPlusW B q.solderForm z.A dz.A s x - fderiv ℝ (q.prescription x) (z.v x) (dz.v x),
       q.diracWithin B z.A dz.v s x + termGauge (q.solderForm x) (dz.A x) (z.v x)) := by
  unfold Equation.linearizationWithin
  rw [termL_eq]
  rfl

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem Equation.linearizationWithin_zero : q.linearizationWithin B z 0 s = 0 := by
  funext x
  rw [linearizationWithin_apply, Configuration.zero_A, Configuration.zero_v, dPlusW_zero, Equation.diracWithin_zero]
  simp

omit [FiniteDimensional ℝ E] in
theorem Equation.linearizationWithin_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x) (hdz' : B.configDifferences.SmoothSectionWithin 1 dz' s x) :
    q.linearizationWithin B z (dz + dz') s x =
      q.linearizationWithin B z dz s x + q.linearizationWithin B z dz' s x := by
  rw [linearizationWithin_apply, linearizationWithin_apply, linearizationWithin_apply, Configuration.add_A, Configuration.add_v,
    dPlusW_add hx hs hB (configuration_A hdz) (configuration_A hdz'),
    Equation.diracWithin_add hx hs hB (configuration_v hdz) (configuration_v hdz')]
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_apply]
  exact Prod.ext (add_sub_add_comm ..) (add_add_add_comm ..)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem Equation.linearizationWithin_smul
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x) (t : ℝ) :
    q.linearizationWithin B z (t • dz) s x = t • q.linearizationWithin B z dz s x := by
  rw [linearizationWithin_apply, linearizationWithin_apply, Configuration.smul_A, Configuration.smul_v,
    dPlusW_smul hx hs hB (configuration_A hdz),
    Equation.diracWithin_smul hx hs hB (configuration_v hdz)]
  rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, smul_apply]
  rw [← smul_sub, ← smul_add]
  rfl

private noncomputable def principalEq (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (s : Set X) :
    Equation X :=
  ⟨θ, θ.leviCivitaWithin B.rotationBundle s, 0⟩

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem principalWithin_apply :
    principalWithin B θ A z s x =
      (dPlusW B θ A z.A s x, (principalEq B θ s).diracWithin B A z.v s x) :=
  rfl

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem principalWithin_zero : principalWithin B θ A 0 s = 0 := by
  funext x
  rw [principalWithin_apply, Configuration.zero_A, Configuration.zero_v,
    dPlusW_zero, Equation.diracWithin_zero]
  rfl

omit [FiniteDimensional ℝ E] in
theorem principalWithin_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hz : B.configDifferences.SmoothSectionWithin 1 z s x) (hz' : B.configDifferences.SmoothSectionWithin 1 z' s x) :
    principalWithin B θ A (z + z') s x =
      principalWithin B θ A z s x + principalWithin B θ A z' s x := by
  rw [principalWithin_apply, principalWithin_apply, principalWithin_apply, Configuration.add_A, Configuration.add_v,
    dPlusW_add hx hs hB (configuration_A hz) (configuration_A hz'),
    Equation.diracWithin_add hx hs hB (configuration_v hz) (configuration_v hz')]
  rfl

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem principalWithin_smul
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hz : B.configDifferences.SmoothSectionWithin 1 z s x) (t : ℝ) :
    principalWithin B θ A (t • z) s x = t • principalWithin B θ A z s x := by
  rw [principalWithin_apply, principalWithin_apply, Configuration.smul_A, Configuration.smul_v,
    dPlusW_smul hx hs hB (configuration_A hz),
    Equation.diracWithin_smul hx hs hB (configuration_v hz)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem Equation.operatorWithin_eq_principalWithin_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (hz : B.configDifferences.SmoothSectionWithin 1 z s x) :
    q.operatorWithin B (Configuration.pair A 0 + z) s x =
      principalWithin B q.solderForm A z s x + q.zeroW B A s x (z x) := by
  let r := principalEq B q.solderForm s
  unfold Equation.operatorWithin
  rw [principalWithin_apply, Configuration.add_A, Configuration.add_v, Configuration.pair_A, Configuration.pair_v, zero_add,
    Equation.FplusWithin_add hx hs hB hA (configuration_A hz),
    diracWithin_diff (q := r) q (q.rotationConnection - r.rotationConnection) rfl (add_sub_cancel _ _).symm]
  unfold Equation.zeroW
  rw [termL_eq]
  apply Prod.ext
  · dsimp only [Prod.fst_add]
    rw [← add_sub_assoc, ← add_assoc, add_comm (dPlusW ..)]
    rfl
  · rfl

section
variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hd_linearization (u v : V) :
    HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)

private theorem hd_quad (u v w : V) :
    HasDerivAt (fun t : ℝ => u + t • v + (t*t) • w) v 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  simpa only [mul_zero, zero_mul, add_zero, zero_smul] using!
    (hd_linearization u v).add ((h.mul h).smul_const w)

private theorem hd_chain (f : V → W) (u v : V) (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t : ℝ => f (u + t • v)) (fderiv ℝ f u v) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f u) (u + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (hd_linearization u v)

end

omit [FiniteDimensional ℝ E] in
private theorem hd_dirac {w : X → Spinor}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 2 s x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v s x) (hw : B.positiveSpinors.SmoothSectionWithin 1 w s x) :
    HasDerivAt (fun t : ℝ => q.diracWithin B (A + t • a) (v + t • w) s x)
      (q.diracWithin B A w s x + termGauge (q.solderForm x) (a x) (v x)) 0 := by
  refine (hd_quad (q.diracWithin B A v s x) _ (termGauge (q.solderForm x) (a x) (w x)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have ht : B.positiveSpinors.SmoothSectionWithin 1 (t • w) s x := hw.const_smul t
  dsimp only
  rw [diracWithin_add_conn, Equation.diracWithin_add_two_aux hx hs hB hv ht,
    Equation.diracWithin_smul_two_aux hx hs hB hw, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    map_smul, smul_apply, map_add, map_smul, smul_add, smul_add, smul_smul]
  rw [← add_assoc, add_assoc (q.diracWithin ..)]

omit [FiniteDimensional ℝ E] in
private theorem curvTerm_smul (t : ℝ) (a : E →L[ℝ] GaugeAlgebra) :
    GaugeAlgebra.curvTerm (t • a) = (t * t) • GaugeAlgebra.curvTerm a := by
  unfold GaugeAlgebra.curvTerm
  rw [Alternating.of1_smul, Alternating.wedge_smul_left, Alternating.wedge_smul_right, smul_smul t, smul_comm]

omit [FiniteDimensional ℝ E] in
theorem Equation.hasDerivAt_FplusWithin_two
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 2 s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) :
    HasDerivAt (fun t : ℝ => q.FplusWithin B (A + t • a) s x) (dPlusW B q.solderForm A a s x) 0 := by
  refine (hd_quad (q.FplusWithin B A s x) _ (DualityComponents.plusVia (q.solderForm x) (GaugeAlgebra.curvTerm (a x))))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have ht : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 (t • a) s x := ha.const_smul t
  dsimp only
  rw [Equation.FplusWithin_add_two_aux hx hs hB hA ht, dPlusW_smul_two_aux hx hs hB ha,
    Pi.smul_apply, curvTerm_smul, map_smul]

omit [FiniteDimensional ℝ E] in
theorem Equation.hasDerivAt_FplusWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) :
    HasDerivAt (fun t : ℝ => q.FplusWithin B (A + t • a) s x) (dPlusW B q.solderForm A a s x) 0 :=
  Equation.hasDerivAt_FplusWithin_two hx hs (hB.of_le le_top) hA ha

omit [FiniteDimensional ℝ E] in
theorem Equation.hasDerivAt_operatorWithin_two
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 2 s x)
    (hz : B.SmoothConfigWithin 1 z s x) (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x)
    (hrx : DifferentiableAt ℝ (q.prescription x) (z.v x)) :
    HasDerivAt (fun t : ℝ => q.operatorWithin B (z + t • dz) s x) (q.linearizationWithin B z dz s x) 0 := by
  rw [linearizationWithin_apply]
  exact ((Equation.hasDerivAt_FplusWithin_two hx hs hB hz.A (configuration_A hdz)).sub
    (hd_chain (q.prescription x) (z.v x) (dz.v x) hrx)).prodMk
      (hd_dirac hx hs hB hz.v (configuration_v hdz))

omit [FiniteDimensional ℝ E] in
theorem Equation.hasDerivAt_operatorWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hz : B.SmoothConfigWithin 1 z s x) (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x)
    (hrx : DifferentiableAt ℝ (q.prescription x) (z.v x)) :
    HasDerivAt (fun t : ℝ => q.operatorWithin B (z + t • dz) s x) (q.linearizationWithin B z dz s x) 0 :=
  Equation.hasDerivAt_operatorWithin_two hx hs (hB.of_le le_top) hz hdz hrx

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem xw_add_aux
    (hz : B.SmoothConfigWithin 1 z s x) (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x) :
    B.SmoothConfigWithin 1 (z + dz) s x :=
  ⟨hz.A.add (configuration_A hdz), hz.v.add (configuration_v hdz)⟩

omit [FiniteDimensional ℝ E] in
theorem Equation.hasDerivAt_operatorWithin_line
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hz : B.SmoothConfigWithin 1 z s x) (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x)
    (hrx : Differentiable ℝ (q.prescription x)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => q.operatorWithin B (z + t • dz) s x)
      (q.linearizationWithin B (z + t₀ • dz) dz s x) t₀ := by
  let z₀ := z + t₀ • dz
  have hz₀ : B.SmoothConfigWithin 1 z₀ s x := xw_add_aux hz (hdz.const_smul t₀)
  have hd := Equation.hasDerivAt_operatorWithin hx hs hB hz₀ hdz (hrx _)
  rw [← sub_self t₀] at hd
  have hs₀ : HasDerivAt (fun t => t - t₀) 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
  have hc := hd.scomp (h := fun t => t - t₀) t₀ hs₀
  rw [one_smul] at hc
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply, z₀]
  rw [add_assoc, ← add_smul, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
private theorem diff_curvTerm :
    Differentiable ℝ (GaugeAlgebra.curvTerm : (E →L[ℝ] GaugeAlgebra) → Alternating E GaugeAlgebra 2) := by
  have h : Differentiable ℝ (Alternating.of1 : (E →L[ℝ] GaugeAlgebra) → Alternating E GaugeAlgebra 1) :=
    Alternating.equiv1.differentiable
  exact (((Alternating.wedgeL (Lie.ad AdjointGaugeGroup)).differentiable.comp h).clm_apply h).const_smul (2⁻¹:ℝ)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem Equation.differentiable_zeroW (hrx : Differentiable ℝ (q.prescription x)) :
    Differentiable ℝ (q.zeroW B A s x) := by
  unfold Equation.zeroW
  simp -index only [termL_eq]
  refine Differentiable.prodMk ?_ ?_
  · exact ((differentiable_const _).add
      ((DualityComponents.plusVia _).differentiable.comp (diff_curvTerm.comp differentiable_fst))).sub
        (hrx.comp differentiable_snd)
  · exact ((termL _).differentiable.comp
      ((differentiable_const _).prodMk differentiable_fst)).clm_apply differentiable_snd

omit [FiniteDimensional ℝ E] in
theorem Equation.linearizationWithin_eq_principalWithin_add
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) (hz : B.configDifferences.SmoothSectionWithin 1 z s x) (hdz : B.configDifferences.SmoothSectionWithin 1 dz s x)
    (hrx : Differentiable ℝ (q.prescription x)) :
    q.linearizationWithin B (Configuration.pair A 0 + z) dz s x =
      principalWithin B q.solderForm A dz s x + fderiv ℝ (q.zeroW B A s x) (z x) (dz x) := by
  have hbase : B.SmoothConfigWithin 1 (Configuration.pair A 0 + z) s x :=
    xw_add_aux ⟨hA, Bundle.smoothSectionWithin_zero⟩ hz
  refine (Equation.hasDerivAt_operatorWithin hx hs hB hbase hdz (hrx _)).unique ?_
  refine ((hd_linearization (principalWithin B q.solderForm A z s x) _).add
    (hd_chain (q.zeroW B A s x) (z x) (dz x)
      (Equation.differentiable_zeroW hrx _))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
  have ht : B.configDifferences.SmoothSectionWithin 1 (t • dz) s x := hdz.const_smul t
  have hzt : B.configDifferences.SmoothSectionWithin 1 (z + t • dz) s x := hz.add ht
  dsimp only [Pi.add_apply]
  rw [add_assoc, Equation.operatorWithin_eq_principalWithin_add hx hs hB hA hzt,
    principalWithin_add hx hs hB hz ht, principalWithin_smul hx hs hB hdz]
  rfl

end Yamabe.Monopole

end

end OAI
