module

public import OAI.Yamabe.LowerBound.StretchingConditions
public import OAI.Yamabe.LowerBound.CuspStretch.PullbackMetric
import OAI.Yamabe.LowerBound.CuspStretch.Interpolation
import OAI.Yamabe.MetricCollapse.CometricAlgebra
import OAI.Yamabe.MetricCollapse.VerticalCoordinates
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Bundle.CoordinateCurvature

/-!
Verify the angular cometric decomposition of the stretched metric on each cuff.
-/

namespace OAI

open Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound.CuspStretch.StretchData

open Manifolds Surgery Pants Klein MetricCollapse

noncomputable section

variable (s : StretchData)

def cometricFamily : FamilyField Pants := fun x =>
  interpolate (radialCutoff s.δ (boundary x)) (relativeGain s.δ (boundary x)) (fun N => (s.pulledMetric N x).inverse)

lemma cometricFamily_one (x : Pants) (N : ℕ) :
    s.cometricFamily x N 1 = (s.pulledMetric N x).inverse := interpolate_one ..

lemma metric_eq_pulledMetric (N : ℕ) : s.cometricFamily.metric N = s.pulledMetric N := by
  funext x
  change (s.cometricFamily x N 1).metric = _
  rw [s.cometricFamily_one]
  exact (s.regular_pulledMetric N x).isGram.metric_inverse

/-! ## In local coordinates -/

variable {f : ℝ × ℝ → Pants} {z : ℝ × ℝ}

lemma chart_regularAt (hf : LocalDiffeomorphismAt ⊤ f z) (N : ℕ) :
    ((s.pulledMetric N).pull f).SmoothMetricAt ⊤ z :=
  (s.regular_pulledMetric N _).pullRiem hf.smoothAt (hf.of_le le_top).diff_bijective.injective

lemma cometricFamily_pull (hf : LocalDiffeomorphismAt ⊤ f z) :
    s.cometricFamily.pull f z = interpolate (radialCutoff s.δ (boundary (f z))) (relativeGain s.δ (boundary (f z)))
      (fun N => ((s.pulledMetric N).pull f z).inverse) := by
  unfold cometricFamily FamilyField.pull
  rw [interpolate_pull]
  refine congrArg (interpolate _ _) (funext fun N => ?_)
  have hi : IsGramIso ((s.pulledMetric N).pull f z) (s.pulledMetric N (f z)) (diff f z) :=
    Riemannian.pullWithin_iso ⟨(hf.of_le le_top).diffEquiv, rfl⟩
  exact hi.inverse.push_inverse (s.regular_pulledMetric N _).isGram

/-! ## Away from the cusp tails; frozen shapes -/

lemma frozen (hf : LocalDiffeomorphismAt ⊤ f z) :
    LocalDecomposition ⊥ (s.cometricFamily.freeze.pull f) z False := by
  let q (y : ℝ × ℝ) := ((s.pulledMetric 0).pull f y).inverse
  have ht : LocalDecomposition ⊥ (fun y => CometricFamily.backgroundTerm (q y) 0) z False := by
    have h := s.chart_regularAt hf 0
    apply LocalDecomposition.backgroundTerm _ smoothAt_const ConstantAlong.bot ConstantAlong.bot _ (.of_forall fun _ => le_rfl)
    · exact h.smoothAt_metric_normed.clm_inverse h.isGram.isInvertible
    · filter_upwards [hf.eventually] with y hy using
        (s.chart_regularAt hy 0).isGram.pos_inverse.positiveSemidefinite
  refine ht.transfer ?_ id
  filter_upwards [hf.eventually] with y hy
  funext N t
  change s.cometricFamily.pull f y 0 t = _
  rw [s.cometricFamily_pull hy, interpolate_initial]
  simp [CometricFamily.backgroundTerm, q]

lemma bulk (hf : LocalDiffeomorphismAt ⊤ f z) (hz : 3 * s.δ < boundary (f z)) :
    LocalDecomposition ⊥ (s.cometricFamily.pull f) z False := by
  -- Here our shape coincides with its frozen version.
  refine (s.frozen hf).transfer ?_ id
  have hc : ContinuousAt (fun y => boundary (f y)) z :=
    continuous_boundary.continuousAt.comp hf.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hz)] with y hy
  refine congrArg (CometricFamily.pull _) ?_
  funext N t
  change s.cometricFamily (f y) N t = s.cometricFamily (f y) 0 t
  unfold cometricFamily
  rw [radialCutoff_zero s.pos hy.le, interpolate_trivial, interpolate_trivial, s.pulledMetric_bulk _ hy, s.pulledMetric_bulk _ hy]

/-! ## In the cuffs -/

def radial (p : ℝ) : Cometric (ℝ × ℝ) :=
  (logarithmicSpeed s.δ p ^ 2)⁻¹ • Cometric.rankOne (1, 0)

def amplitude (p : ℝ) : ℝ := (radius s.δ p ^ 2)⁻¹

def angular (p : ℝ) : Cometric (ℝ × ℝ) :=
  s.amplitude p • Cometric.rankOne (0, 1)

/-- In cuff coordinates the cometric family is the sum of a radial and an angular body
and an exponential term. -/
def model : FamilyField (ℝ × ℝ) := fun z =>
  CometricFamily.backgroundTerm (s.radial z.1) (relativeGain s.δ z.1) +
  CometricFamily.backgroundTerm (s.angular z.1) 0 +
  CometricFamily.exponentialTerm (0, 1) (s.amplitude z.1) (radialCutoff s.δ z.1)

lemma cometricFamily_cuff (i : Fin 3) (hz : |z.1| < width) (hr : z.1 < s.ρ) :
    s.cometricFamily.pull (cuffL i) z = s.model z := by
  have hl := cuffL_localDiffeomorphismAt i hz
  have hb : boundary (cuffL i z) = z.1 := boundary_cuff i hz
  rw [s.cometricFamily_pull hl, hb]
  refine interpolate_eq radialCutoff_nonneg (relativeGain_nonneg s.pos) (fun N => ?_) rfl
  -- Inverting the two diagonal entries
  have h := (s.chart_regularAt hl N).isGram
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨u, rfl⟩ := h.isInvertible.surjective w
  rw [h.inverse_apply]
  have hs := logarithmicSpeed_pos (p := z.1) s.pos
  have hd := relativeGain_nonneg (p := z.1) s.pos
  have hr' := radius_pos (p := z.1) s.pos
  rw [mul_assoc (2 : ℝ), two_mul, Real.exp_add]
  ext <;>
    simp [radial, angular, amplitude, s.pulledMetric_cuff N i hz hr, stretchedRadius, Real.exp_neg] <;>
    field_simp

lemma constantAlong_angularSubspace {A : Type} (a : ℝ → A) : ConstantAlong angularSubspace
    (fun y => a y.1) z :=
  .of_forall fun _ h => congrArg a (sub_eq_zero.mp (mem_angularSubspace.mp h))

lemma model_localDecomposition (z : ℝ × ℝ) :
    LocalDecomposition angularSubspace s.model z (z.1 ≤ 2 * s.δ) := by
  have hs := logarithmicSpeed_contDiff s.pos
  have hs2 (p : ℝ) : 0 < (logarithmicSpeed s.δ p) ^ 2 := pow_pos (logarithmicSpeed_pos s.pos) _
  have hr : LocalDecomposition angularSubspace (fun y =>
      CometricFamily.backgroundTerm (s.radial y.1) (relativeGain s.δ y.1)) z False := by
    refine LocalDecomposition.backgroundTerm ?_ (SmoothAt.of_contDiff ((relativeGain_contDiff s.pos).comp contDiff_fst))
      (constantAlong_angularSubspace _) (constantAlong_angularSubspace _) ?_ (.of_forall fun _ => relativeGain_nonneg s.pos)
    · exact SmoothAt.of_contDiff ((((hs.pow 2).inv fun p => (hs2 p).ne').comp contDiff_fst).smul
        contDiff_const)
    · exact .of_forall fun _ => (Cometric.PositiveSemidefinite.rankOne _).smul (inv_pos.mpr (hs2 _)).le
  have hr2 (p : ℝ) : 0 < (radius s.δ p) ^ 2 := pow_pos (radius_pos s.pos) _
  have ham : SmoothAt ⊤ (fun y => s.amplitude y.1) z :=
    SmoothAt.of_contDiff (((radius_contDiff.pow 2).inv fun p => (hr2 p).ne').comp contDiff_fst)
  have hap (p) : 0 < s.amplitude p := inv_pos.mpr (hr2 p)
  have ha : LocalDecomposition angularSubspace (fun y => CometricFamily.backgroundTerm (s.angular y.1) 0) z False :=
    LocalDecomposition.backgroundTerm (ham.smul smoothAt_const) smoothAt_const (constantAlong_angularSubspace _) ConstantAlong.const
      (.of_forall fun _ => (Cometric.PositiveSemidefinite.rankOne _).smul (hap _).le)
      (.of_forall fun _ => le_rfl)
  have hb : LocalDecomposition angularSubspace (fun y => CometricFamily.exponentialTerm (0, 1) (s.amplitude y.1) (radialCutoff s.δ y.1)) z
      (z.1 ≤ 2 * s.δ) := by
    refine LocalDecomposition.exponentialTerm (mem_angularSubspace.mpr rfl) ham
      (SmoothAt.of_contDiff (radialCutoff_contDiff.comp contDiff_fst)) (constantAlong_angularSubspace _) (constantAlong_angularSubspace _)
      (hap _) (.of_forall fun _ => radialCutoff_nonneg) (fun h => ⟨by simp, ?_⟩)
    rw [radialCutoff_one s.pos h]
    exact zero_lt_one
  exact ((hr.add ha).add hb).transfer (EventuallyEq.refl _ _) Or.inr

public theorem exists_stretch : ∃ t, StretchedFamily s.ρ s.δ t := by
  refine ⟨s.cometricFamily, s.ρ_lt, s.pos, s.small, ?_, ?_, s.bulk, s.frozen,
    fun _ _ => interpolate_zero .., ?_, ?_, ?_, ?_⟩
  · intro x; rw [InitiallyPositive, s.cometricFamily_one]; exact (s.regular_pulledMetric 0 x).isGram.pos_inverse
  · intro i z hz hr
    refine (s.model_localDecomposition z).transfer ?_ id
    filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hz hr)] with y hy
    exact s.cometricFamily_cuff i (abs_lt.mpr ⟨hy.1, hy.2.trans s.ρ_lt⟩) hy.2
  · intro x t; rw [s.cometricFamily_one]; exact interpolate_initial ..
  · intro N; rw [s.metric_eq_pulledMetric]; exact s.regular_pulledMetric N
  · intro N; rw [s.metric_eq_pulledMetric]; exact s.volume_pulledMetric_le N
  · intro N x; rw [s.metric_eq_pulledMetric]; exact s.scalar_pulledMetric N x

end

end Yamabe.LowerBound.CuspStretch.StretchData

end OAI
