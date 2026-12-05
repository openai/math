module

public import OAI.Yamabe.Localization.CutoffProperties
public import OAI.Yamabe.Localization.EquationConstructionDef
import OAI.Yamabe.Monopole.CalibrationExistence
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

/-! Local agreements and estimates for synthesized equations. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

public theorem weightFactor_pos {B : ℝ} (hB : 1 ≤ B) : 0 < weightFactor B :=
  mul_pos (zero_lt_one.trans_le hB)
    ((zero_lt_two.trans_le Calibration.coefficients_good.two_le_low).trans_le (le_max_left ..))

private lemma amplified {B w : ℝ} (hB : 1 ≤ B) (hw : B⁻¹ ≤ w) :
    max Calibration.coefficients.lowerThreshold (8 * B ^ 2) ≤ weightFactor B * w := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (weightFactor_pos hB).le)
  unfold weightFactor
  rw [mul_comm B, mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hB).ne', mul_one]

public theorem low_le_maxWeight {B : ℝ} (hB : 1 ≤ B) :
    Calibration.coefficients.lowerThreshold ≤ maxWeight B :=
  (le_max_left ..).trans (amplified hB ((inv_le_one_of_one_le₀ hB).trans hB))

public theorem one_le_calibrationBound {B : ℝ} (_hB : 1 ≤ B) : 1 ≤ calibrationBound B :=
  Calibration.coefficients_good.one_le_high _

public theorem torsionTolerance_pos {B : ℝ} (hB : 1 ≤ B) : 0 < torsionTolerance B :=
  inv_pos.mpr (zero_lt_one.trans_le (one_le_calibrationBound hB))

public theorem torsionTolerance_le_one {B : ℝ} (hB : 1 ≤ B) : torsionTolerance B ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_calibrationBound hB)

venues X E
variable {b : HybridGeometry X} {B C t : ℝ} {o : Orientation X} {P : Bundle X SO4}
    {q : Equation X} {x : X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem BoundAt.weight (h : b.BoundAt B C x) (hB : 1 ≤ B)
    (hx : 0 < b.σ x) :
    weightFactor B * (b.kahlerData x).q ∈ Icc Calibration.coefficients.lowerThreshold (maxWeight B) :=
  ⟨(le_max_left ..).trans (amplified hB (h.almostKahler hx).q.1),
    mul_le_mul_of_nonneg_left (h.almostKahler hx).q.2 (weightFactor_pos hB).le⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem BoundAt.torsion (h : b.BoundAt B C x) (hB : 1 ≤ B)
    (hx : 0 < b.σ x) :
    (TwistedAlmostKahler.torsion (b.g x) (b.kahlerData x)).norm ^ 2 ≤ weightFactor B * (b.kahlerData x).q / 8 := by
  obtain ⟨_, hp, hn⟩ := TwistedAlmostKahler.torsion_bounds (b.g x) (b.kahlerData x)
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 8)]
  apply le_trans _ ((le_max_right ..).trans (amplified hB (h.almostKahler hx).q.1))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hp.trans hn) (h.almostKahler hx).norm _) (by norm_num)

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

public theorem AssociatedEquation.valid (hs : b.AssociatedEquation o P q B t)
    (hg : b.Regular o) (hx : 0 < b.σ x) :
    TwistedAlmostKahler.Valid q.solderForm.orient q.metric b.kahlerData x := by
  rw [hs.orient, hs.metric]
  exact hg.almostKahler hx

public theorem AssociatedEquation.α_eq_almostKahler (hs : b.AssociatedEquation o P q B t)
    (hg : b.Regular o) (hx : 0.4 < b.σ x) :
    q.rotationConnection =ᶠ[𝓝 x] TwistedAlmostKahler.conn P q.solderForm b.kahlerData := by
  filter_upwards [hg.σ.continuous.continuousAt.eventually (lt_mem_nhds hx)]
    with y (hy : 0.4 < b.σ y)
  rw [congrArg Equation.rotationConnection hs.equation]
  simp only [HybridGeometry.equation, equationCutoff_one hy.le, one_smul]
  rfl

public theorem AssociatedEquation.prescription_eq_almostKahler (hs : b.AssociatedEquation o P q B t)
    (hx : 0.4 < b.σ x) :
    q.prescription x = TwistedAlmostKahler.prescription Calibration.coefficients t (weightFactor B) (b.kahlerData x) (q.solderForm x) := by
  rw [congrArg Equation.prescription hs.equation]
  funext v
  simp only [HybridGeometry.equation, equationCutoff_one hx.le, sub_self, zero_smul, one_smul, zero_add]

public theorem AssociatedEquation.α_eq_lc (hs : b.AssociatedEquation o P q B t)
    (hg : b.Regular o) (hx : b.σ x < 0.2) :
    q.rotationConnection =ᶠ[𝓝 x] q.solderForm.leviCivita P := by
  filter_upwards [hg.σ.continuous.continuousAt.eventually (gt_mem_nhds hx)]
    with y (hy : b.σ y < 0.2)
  rw [congrArg Equation.rotationConnection hs.equation]
  simp only [HybridGeometry.equation, equationCutoff_zero hy.le, zero_smul, add_zero]

public theorem AssociatedEquation.prescription_eq_ordinary (hs : b.AssociatedEquation o P q B t)
    (hx : b.σ x < 0.2) :
    q.prescription x = (Equation.ordinary P q.solderForm).prescription x := by
  rw [congrArg Equation.prescription hs.equation]
  funext v
  simp only [HybridGeometry.equation, equationCutoff_zero hx.le, sub_zero, zero_smul, one_smul, add_zero]

public theorem equation_of_σ_zero (hb : b.σ = fun _ => 0)
    (P : Bundle X SO4) (θ : Solder X E4) (B t : ℝ) :
    b.equation P θ B t = Equation.ordinary P θ := by
  have hm (x : X) : b.equationCutoff x = 0 := equationCutoff_zero (by rw [hb]; norm_num)
  refine Equation.ext rfl ?_ ?_
  · funext x
    simp only [HybridGeometry.equation, hm, zero_smul, add_zero]
    rfl
  · funext x v
    simp only [HybridGeometry.equation, hm, sub_zero, one_smul, zero_smul, add_zero]

end

end Yamabe.Localization.HybridGeometry

end
end OAI

namespace OAI

/-! Local agreements and estimates for synthesized equations. -/

set_option autoImplicit false
public section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {b : HybridGeometry X} {B C t : ℝ} {o : Orientation X} {P : Bundle X SO4}
    {q : Equation X} {x : X}

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

end

end Yamabe.Localization.HybridGeometry

end

end OAI
