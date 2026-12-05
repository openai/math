module
public import OAI.Yamabe.Clutching.ChargeInsertion
public import OAI.Yamabe.Clutching.RadialIntegral
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Monopole.QuaternionSmooth
import OAI.Yamabe.Monopole.QuaternionLieAdjoint
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.Lie.Bracket

namespace OAI

/-!
# Realization of the generating clutches

Cut off the pure gauge of a single power-one quaternion factor. Compute
the curvature of this radial gauge field, Chern–Weil density, and charge.
Also treats the inverse by a gauge transformation off zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Clutching.Normalize

open Manifolds Monopole Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

local notation "T" => trivB E4

open scoped ContDiff Quaternion RealInnerProductSpace

variable {x : E4}

lemma smooth_hat (hx : x ≠ 0) : SmoothAt ⊤ RoundSphere.unitQuaternion x :=
  Sp1.sw_iff_coe.mpr (SmoothAt.of_contDiffOn RoundSphere.contDiffOn_coe_unitQuaternion (isOpen_ne.mem_nhds hx))

lemma leftD_hat (hx : x ≠ 0) (w : E4) :
    ImaginaryQuaternion.quat (Lie.logDerivative RoundSphere.unitQuaternion x w) = (u x)⁻¹ * fderiv ℝ u x w := by
  let a y := (RoundSphere.unitQuaternion x)⁻¹ * RoundSphere.unitQuaternion y
  let l := Lie.log Sp1 ∘ a
  have ha : SmoothAt ⊤ a x := smoothAt_const.gmul (smooth_hat hx)
  have ha0 : a x = 1 := inv_mul_cancel _
  have hl : SmoothAt ⊤ l x := SmoothAt.comp (by rw [ha0]; exact Lie.smoothAt_log _) ha
  have he : HasFDerivAt NormedSpace.exp (1 : ℍ →L[ℝ] ℍ) (ImaginaryQuaternion.quat (l x)) := by
    simp only [l, Function.comp_apply, ha0, Lie.log_one, map_zero]
    exact hasFDerivAt_exp_zero
  have h := he.comp x (ImaginaryQuaternion.quat.hasFDerivAt.comp x
    (hl.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
  have ht : Tendsto a (𝓝 x) (𝓝 1) := ha0 ▸ ha.continuousAt
  have hd := ((u_smooth hx).differentiableAt one_ne_zero).hasFDerivAt.const_mul (u x)⁻¹
  rw [Lie.logDerivative_eq_fderiv]
  suffices eq : (fun y => (u x)⁻¹ * u y) =ᶠ[𝓝 x]
      (fun y => NormedSpace.exp (ImaginaryQuaternion.quat (l y))) from
    DFunLike.congr_fun ((h.congr_of_eventuallyEq eq).unique hd) w
  filter_upwards [ht.eventually (Lie.exp_log_ee Sp1)] with y hy
  rw [← Sp1.coe_exp, show Sp1.exp (l y) = a y from hy]
  simp [a, u, Quaternion.inv_def]

variable {g : Clutch} {χ : ℝ → ℝ}

/-- Radially cut-off pure gauge. -/
def cut (g : Clutch) (χ : ℝ → ℝ) : Potential :=
  fun x => χ ‖x‖ • act g 0 x

lemma radial_smooth (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ) :
    SmoothWithin ⊤ (fun x => χ ‖x‖) univ x :=
  SmoothAt.of_contDiffOn
    (hc.comp_contDiffOn (contDiffOn_id.norm ℝ (s := {0}ᶜ) fun _ hx => hx))
    (isOpen_ne.mem_nhds hx)

lemma smooth_cut (hx : x ≠ 0) (hg : SmoothWithin ⊤ g univ x) (hc : ContDiff ℝ ∞ χ) :
    Bundle.SmoothConnectionWithin T ⊤ (cut g χ) univ x :=
  Bundle.smoothConnectionWithin_one_iff.mpr
    ((Bundle.smoothConnectionWithin_one_iff.mp (smooth_act hg (smooth_zero x))).smul (radial_smooth hx hc))

/-- Maurer–Cartan. -/
lemma mc (hg : SmoothWithin ⊤ g univ x) (w z : E4) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (act g 0 y)) univ x ![w, z] =
      -Lie.ad AdjointGaugeGroup (act g 0 x w) (act g 0 x z) := by
  have h : Bundle.curvatureWithin 1 (act g 0) univ x = 0 :=
    (Bundle.curvatureWithin_potentialWithin (mem_univ _) uniqueDiffOnLeaves_univ Bundle.regularWithin_one Bundle.smoothConnectionWithin_one_zero
      (Bundle.smoothFrameWithin_one.mpr (hg.of_le le_top))).trans (by simp)
  rw [eq_neg_iff_add_eq_zero, ← Bundle.one_curvatureWithin_apply, h]
  rfl

lemma diff_radial (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ) (w : E4) :
    diffWithin (fun x => χ ‖x‖) univ x w =
      deriv χ ‖x‖ * fderiv ℝ (fun x : E4 => ‖x‖) x w := by
  rw [diffWithin_selfModel, fderivWithin_univ]
  have h := (hc.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (((contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero).hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv w

lemma curv_cut (hx : x ≠ 0) (hg : SmoothWithin ⊤ g univ x)
    (hc : ContDiff ℝ ∞ χ) (w z : E4) :
    Bundle.curvatureWithin 1 (cut g χ) univ x ![w, z] =
      (deriv χ ‖x‖ * fderiv ℝ (fun x : E4 => ‖x‖) x w) • act g 0 x z -
      (deriv χ ‖x‖ * fderiv ℝ (fun x : E4 => ‖x‖) x z) • act g 0 x w +
      ((χ ‖x‖)^2 - χ ‖x‖) • Lie.ad AdjointGaugeGroup (act g 0 x w) (act g 0 x z) := by
  rw [Bundle.one_curvatureWithin_apply]
  simp only [cut, Alternating.of1_smul]
  rw [exteriorDerivativeWithin_smul (mem_univ x) uniqueDiffOnLeaves_univ ((radial_smooth hx hc).of_le le_top)
    ((Bundle.smoothConnectionWithin_one_iff.mp ((smooth_act hg (smooth_zero x)).of_le le_top)).alternatingTensors_of1)]
  simp [Alternating.scalarWedge_one_one, mc hg w z, diff_radial hx hc]
  rw [smul_smul, sub_smul, sq]
  abel

def unitClutch (c : Fin 3) : Clutch :=
  AdjointGaugeGroup.node c ∘ RoundSphere.unitQuaternion

lemma smooth_unitClutch (c : Fin 3) (hx : x ≠ 0) :
    SmoothWithin ⊤ (unitClutch c) univ x :=
  ((AdjointGaugeGroup.node c).smooth _).comp (smooth_hat hx)

lemma unitClutch_act (c : Fin 3) (hx : x ≠ 0) (w : E4) :
    act (unitClutch c) 0 x w =
      (AdjointGaugeGroup.node c).dLie (Lie.logDerivative RoundSphere.unitQuaternion x w) := by
  rw [← Lie.logDerivative_hom_apply (AdjointGaugeGroup.node c) ((smooth_hat hx).of_le le_top)]
  unfold act Bundle.potential Bundle.potentialWithin
  rw [Bundle.one_gaugeWithin, inv_inv, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- The quaternion curvature formula computes the only potentially nonzero node
of the actual curvature. -/
lemma unit_curv (c : Fin 3) (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ) (w z : E4) :
    ∃ p : ImaginaryQuaternion,
      Bundle.curvatureWithin 1 (cut (unitClutch c) χ) univ x ![w, z] = GaugeAlgebra.incl c p ∧
      ImaginaryQuaternion.quat p = cutF χ x w z := by
  rw [curv_cut hx (smooth_unitClutch c hx) hc,
      unitClutch_act c hx, unitClutch_act c hx, ← SmoothGroupHom.dLie_ad,
      ← map_smul (AdjointGaugeGroup.node c).dLie, ← map_smul (AdjointGaugeGroup.node c).dLie,
      ← map_smul (AdjointGaugeGroup.node c).dLie, ← map_sub, ← map_add, AdjointGaugeGroup.dLie_node]
  refine ⟨_, rfl, ?_⟩
  simp only [map_add, map_sub, map_smul, Sp1.quat_lie_ad, leftD_hat hx, cutF]

def basisQ (c : Fin 3) : Weight :=
  fun i => if some c = i then 1 else 0

lemma unit_pair (c : Fin 3) (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ)
    (i : Node) (w z y t : E4) :
    chargePairing i
        (Bundle.curvatureWithin 1 (cut (unitClutch c) χ) univ x ![w, z])
        (Bundle.curvatureWithin 1 (cut (unitClutch c) χ) univ x ![y, t]) =
      ⟪cutF χ x w z, cutF χ x y t⟫ * basisQ c i := by
  obtain ⟨p, hp, hp'⟩ := unit_curv c hx hc w z
  obtain ⟨q, hq, hq'⟩ := unit_curv c hx hc y t
  rw [hp, hq, cwPair_apply, ← hp', ← hq', ImaginaryQuaternion.inner_quat]
  by_cases hi : some c = i
  · subst i
    simp [basisQ]
  · simp [basisQ, hi]

lemma unit_density (c : Fin 3) (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ)
    (i : Node) :
    density (cut (unitClutch c) χ) i x = -2 * radial χ ‖x‖ * basisQ c i := by
  have e : chernWeilWithin 1 (cut (unitClutch c) χ) univ i x (v x) =
      -density (cut (unitClutch c) χ) i x :=
    alt_vect _ (u_norm x) (chernWeilWithin 1 (cut (unitClutch c) χ) univ i x).toAlternatingMap
  rw [← neg_neg (density ..), ← e, chernWeilWithin_eval, ← ff_cutF χ hx]
  simp only [unit_pair c hx hc, ff]
  ring

lemma cut_act_inv (hg : SmoothWithin ⊤ g univ x) :
    act g⁻¹ (cut g (fun r => 1 - χ r)) x = cut g⁻¹ χ x := by
  -- affineness of change of potential, sending act g 0 to zero
  have h := act_mul hg hg.ginv 0
  change act (g * g⁻¹) 0 x = act g⁻¹ (act g 0) x at h
  rw [mul_inv_cancel, act_one] at h
  have diff (A : Potential) :
      act g⁻¹ A x - act g⁻¹ 0 x =
        (Lie.Ad AdjointGaugeGroup ((g⁻¹) x)⁻¹).toContinuousLinearMap ∘L A x := by
    unfold act Bundle.potential
    rw [Bundle.potentialWithin_sub_potentialWithin, Pi.zero_apply, sub_zero]
  rw [← sub_add_cancel (act g⁻¹ _ x) (act g⁻¹ 0 x), diff]
  unfold cut
  rw [ContinuousLinearMap.comp_smul, ← diff, ← h, Pi.zero_apply, zero_sub,
    sub_smul, one_smul, smul_neg]
  abel

lemma inv_unit_density (c : Fin 3) (hx : x ≠ 0) (hc : ContDiff ℝ ∞ χ)
    (i : Node) :
    density (cut (unitClutch c)⁻¹ χ) i x = 2 * radial χ ‖x‖ * basisQ c i := by
  have sm := smooth_unitClutch c hx
  have smi : SmoothWithin ⊤ (unitClutch c)⁻¹ univ x := sm.ginv
  have hc' : ContDiff ℝ ∞ (fun r => 1 - χ r) := contDiff_const.sub hc
  have eq : act (unitClutch c)⁻¹ (cut (unitClutch c) (fun r => 1 - χ r))
      =ᶠ[𝓝 x] cut (unitClutch c)⁻¹ χ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact cut_act_inv (smooth_unitClutch c hy)
  have h : density (cut (unitClutch c)⁻¹ χ) i x =
      density (cut (unitClutch c) (fun r => 1 - χ r)) i x := by
    unfold density
    rw [← chernWeil_congr eq, chernWeil_act smi (smooth_cut hx sm hc')]
  rw [h, unit_density c hx hc', radial_compl]
  ring

lemma realized_cut {q : Weight}
    (sm : ∀ x : E4, x ≠ 0 → SmoothWithin ⊤ g univ x)
    (d : ∀ x : E4, x ≠ 0 → ∀ χ, ContDiff ℝ ∞ χ → ∀ i,
      density (cut g χ) i x = 2 * radial χ ‖x‖ * q i) :
    Realized g q := by
  refine ⟨sm, fun R hR => ?_⟩
  obtain ⟨χ, hc, hz, ho, hi, hq⟩ := cutoff_exists hR
  have az : cut g χ =ᶠ[𝓝 0] 0 := by
    filter_upwards [hz] with x hx
    simp [cut, hx]
  refine ⟨cut g χ, ?_, az, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact smooth_congr az (smooth_zero _)
    · exact smooth_cut hx (sm x hx) hc
  · intro x hx
    rw [cut, ho _ hx.le, one_smul]
  · intro i
    have e : density (cut g χ) i = fun x => 2 * radial χ ‖x‖ * q i := by
      funext x
      by_cases hx : x = 0
      · subst x
        rw [density, chernWeil_congr az, chernWeil_triv_zero]
        simp [radial]
      · exact d x hx χ hc i
    rw [e]
    refine ⟨(hi.const_mul 2).mul_const _, ?_⟩
    rw [integral_mul_const, integral_const_mul, hq]
    ring

lemma realized_z (c : Fin 3) (n : ℤ) :
    Realized (unitClutch c ^ (-n)) (n • basisQ c) := by
  have h : Realized (unitClutch c) (-basisQ c) := by
    refine realized_cut (fun _ hx => smooth_unitClutch c hx) ?_
    intro x hx χ hc i
    rw [unit_density c hx hc, Pi.neg_apply]
    ring
  have hi : Realized (unitClutch c)⁻¹ (basisQ c) :=
    realized_cut (fun _ hx => (smooth_unitClutch c hx).ginv)
      (fun _ hx _ hc => inv_unit_density c hx hc)
  simpa using h.zpow (by simpa using hi) (-n)

lemma decomp (a : Fin 3 → Sp1) :
    AdjointGaugeGroup.proj (GaugeGroup.proj (CoveringGaugeGroup.mk a 1)) =
      AdjointGaugeGroup.node 0 (a 0) * AdjointGaugeGroup.node 1 (a 1) * AdjointGaugeGroup.node 2 (a 2) := by
  have : CoveringGaugeGroup.mk a 1 =
      CoveringGaugeGroup.incl 0 (a 0) * CoveringGaugeGroup.incl 1 (a 1) * CoveringGaugeGroup.incl 2 (a 2) := by
    apply CoveringGaugeGroup.ext
    · intro i
      fin_cases i <;> simp
    · simp
  simp [this]

public theorem realized_triple (n : Fin 3 → ℤ) :
    Realized
      (fun x => AdjointGaugeGroup.proj (GaugeGroup.proj
        (CoveringGaugeGroup.mk (fun i => RoundSphere.unitQuaternion x ^ (-(n i))) 1)))
      (ofTriple n) := by
  have g :
      (fun x => AdjointGaugeGroup.proj (GaugeGroup.proj
        (CoveringGaugeGroup.mk (fun i => RoundSphere.unitQuaternion x ^ (-(n i))) 1))) =
      unitClutch 0 ^ (-(n 0)) * unitClutch 1 ^ (-(n 1)) * unitClutch 2 ^ (-(n 2)) := by
    funext x
    simp only [decomp, map_zpow, Pi.mul_apply, Pi.pow_apply, unitClutch, Function.comp_apply]
  have q :
      ofTriple n = n 0 • basisQ 0 + n 1 • basisQ 1 + n 2 • basisQ 2 := by
    funext i
    cases i with
    | none => simp [basisQ]
    | some i => fin_cases i <;> simp [basisQ]
  rw [g, q]
  exact ((realized_z _ _).mul (realized_z _ _)).mul (realized_z _ _)

end Yamabe.Clutching.Normalize

end

end OAI
