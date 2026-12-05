module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import OAI.Yamabe.Surgery.SectorEstimates.Aggregate
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Density.NullImages
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# A cube Sobolev inequality

We need a 4-dimensional Gagliardo-Nirenberg-Sobolev inequality without
requiring boundary values around the box. Use Mathlib's grid-lines lemma
as in the zero-boundary case there, but include an undifferentiated term.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Yamabe.Surgery.SectorEstimates

/-! ## Interval estimate -/

private lemma line_core
    {v v' m : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (v' t) t)
    (hd : ContinuousOn v' (Icc (0:ℝ) 1))
    (hm : ContinuousOn m (Icc (0:ℝ) 1))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |v t| + |v' t| ≤ m t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |v t| ≤ ∫ s in Icc (0:ℝ) 1, m s := by
  have hv : ContinuousOn v (Icc (0:ℝ) 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hv.abs
  have hsub := uIcc_subset_Icc ha ht
  have hu : |v t| - |v a| ≤ ∫ s in Icc (0:ℝ) 1, |v' s| := calc
    _ ≤ ‖v t - v a‖ := abs_sub_abs_le_abs_sub _ _
    _ = ‖∫ s in a..t, v' s‖ :=
      congrArg _ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hderiv s (hsub hs)) (hd.mono hsub).intervalIntegrable).symm
    _ ≤ ∫ s in uIoc a t, |v' s| := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ _ := setIntegral_mono_set hd.abs.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ h ↦ uIoc_subset_uIcc.trans hsub h)
  calc
    _ ≤ |v a| + ∫ s in Icc (0:ℝ) 1, |v' s| := by linarith
    _ = ∫ s in Icc (0:ℝ) 1, |v a| + |v' s| := by
      rw [integral_add continuousOn_const.integrableOn_Icc hd.abs.integrableOn_Icc,
        setIntegral_const]
      simp
    _ ≤ _ := setIntegral_mono_on (continuousOn_const.add hd.abs).integrableOn_Icc
      hm.integrableOn_Icc measurableSet_Icc
      (fun s hs ↦ (add_le_add_left (hmin hs) _).trans (hb s hs))

private lemma line
    {u u' e : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (u' t) t)
    (hd : ContinuousOn u' (Icc (0:ℝ) 1))
    (he : ContinuousOn e (Icc (0:ℝ) 1))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, u t ^ 2 ≤ e t ∧ u' t ^ 2 ≤ e t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |u t| ^ 3 ≤ ∫ s in Icc (0:ℝ) 1, 4 * (u s ^ 2 * √(e s)) := by
  have hu : ContinuousOn u (Icc (0:ℝ) 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  rw [← abs_pow]
  apply line_core (v := fun s ↦ u s ^ 3) (v' := fun s ↦ 3 * u s ^ 2 * u' s) _ _ _ _ ht
  · intro s hs
    simpa using! (hderiv s hs).pow 3
  · fun_prop
  · fun_prop
  · intro s hs
    have h1 := Real.sqrt_le_sqrt (hb s hs).1
    have h2 := Real.sqrt_le_sqrt (hb s hs).2
    rw [Real.sqrt_sq_eq_abs] at h1 h2
    calc
      _ = u s ^ 2 * |u s| + 3 * u s ^ 2 * |u' s| := by
        rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_mul, abs_of_nonneg (show 0 ≤ 3 * u s ^ 2 by positivity)]
      _ ≤ u s ^ 2 * √(e s) + 3 * u s ^ 2 * √(e s) := by gcongr
      _ = _ := by ring

local notation "QSpace" => Fin 4 → ℝ
local notation "Q" => Icc (0 : Fin 4 → ℝ) 1

private lemma line_maps {x : QSpace} (hx : x ∈ Q) (i : Fin 4) :
    MapsTo (Function.update x i) (Icc (0:ℝ) 1) Q := by
  intro t ht
  constructor
  · intro j
    by_cases h : j = i
    · simpa [h] using ht.1
    · simpa [h] using hx.1 j
  · intro j
    by_cases h : j = i
    · simpa [h] using ht.2
    · simpa [h] using hx.2 j

private lemma line_bound
    {u e : (Fin 4 → ℝ) → ℝ}
    (hu : ∀ x ∈ Q, ContDiffAt ℝ 1 u x)
    (he : ContinuousOn e Q)
    (hb : ∀ x ∈ Q, u x ^ 2 ≤ e x ∧
      ∀ i, (fderiv ℝ u x (Pi.single i 1))^2 ≤ e x)
    {x : QSpace} (hx : x ∈ Q) (i : Fin 4) :
    |u x| ^ 3 ≤ ∫ t in Icc (0:ℝ) 1,
      4 * (u (Function.update x i t)^2 * √(e (Function.update x i t))) := by
  let p := Function.update x i
  have hm : MapsTo p (Icc (0:ℝ) 1) Q := line_maps hx i
  have hp : Continuous p :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_update x i t).continuousAt
  have hdu : ContinuousOn (fderiv ℝ u) Q :=
    fun y hy ↦ ((hu y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
  calc
    _ = |(u ∘ p) (x i)| ^ 3 := by simp [p]
    _ ≤ _ := line (u' := fun t ↦ fderiv ℝ u (p t) (Pi.single i 1)) (e := e ∘ p)
      (fun t ht ↦ ((hu _ (hm ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_update x i t))
      ((hdu.comp hp.continuousOn hm).clm_apply continuousOn_const)
      (he.comp hp.continuousOn hm)
      (fun _ ht ↦ ⟨(hb _ (hm ht)).1, (hb _ (hm ht)).2 i⟩)
      ⟨hx.1 i, hx.2 i⟩

/-! ## Grid lines on the cube -/

private lemma grid
    {u m : (Fin 4 → ℝ) → ℝ}
    (hu : ContinuousOn u Q)
    (hm : ContinuousOn m Q)
    (hm0 : ∀ x ∈ Q, 0 ≤ m x)
    (h : ∀ x ∈ Q, ∀ i : Fin 4, |u x|^3 ≤ ∫ t in Icc (0:ℝ) 1, m (Function.update x i t)) :
    (∫ x in Q, u x ^ 4)^3 ≤ (∫ x in Q, m x)^4 := by
  classical
  let M : (Fin 4 → ℝ) → ℝ≥0∞ := (Q).piecewise (fun x ↦ ENNReal.ofReal (m x)) (fun _ ↦ 0)
  have hM : Measurable M :=
    (ENNReal.continuous_ofReal.comp_continuousOn hm).measurable_piecewise continuousOn_const measurableSet_Icc
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  have : SigmaFinite μ := inferInstanceAs (SigmaFinite (volume.restrict _))
  have hmInt :
      ENNReal.ofReal (∫ x in Q, m x) = ∫⁻ x in Q, M x := by
    rw [ofReal_integral_eq_lintegral_ofReal hm.integrableOn_Icc
      ((ae_restrict_mem measurableSet_Icc).mono hm0)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp [M,hx]
  have hline (x) (hx : x ∈ Q) (i : Fin 4) :
      ENNReal.ofReal |u x| ≤ (∫⁻ t, M (Function.update x i t) ∂μ) ^ (1/3 : ℝ) := by
    have hp : Continuous (Function.update x i) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_update x i t).continuousAt
    have hint : IntegrableOn (fun t ↦ m (Function.update x i t)) (Icc (0:ℝ) 1) :=
      (hm.comp hp.continuousOn (line_maps hx i)).integrableOn_Icc
    have hnn : ∀ᵐ t ∂μ, 0 ≤ m (Function.update x i t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hm0 _ (line_maps hx i ht)
    have hm3 : ENNReal.ofReal |u x| ^ 3 ≤ ∫⁻ t, M (Function.update x i t) ∂μ := calc
      _ = ENNReal.ofReal (|u x| ^ 3) := (ENNReal.ofReal_pow (abs_nonneg _) _).symm
      _ ≤ ENNReal.ofReal (∫ t, m (Function.update x i t) ∂μ) := ENNReal.ofReal_le_ofReal (h x hx i)
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp [M, line_maps hx i ht]
    have hm3' := ENNReal.rpow_le_rpow hm3 (show (0:ℝ) ≤ 1/3 by norm_num)
    rwa [← ENNReal.rpow_natCast_mul, show (↑(3:ℕ) : ℝ) * (1/3) = 1 by norm_num,
      ENNReal.rpow_one] at hm3'
  have hprod := lintegral_mul_prod_lintegral_pow_le (fun _ : Fin 4 ↦ μ)
    (p := 1/3) (by norm_num) (by norm_num) hM
  have hQ : Measure.pi (fun _ : Fin 4 ↦ μ) = volume.restrict Q := by
    rw [← pi_univ_Icc]
    exact (Measure.restrict_pi_pi _ _).symm
  rw [hQ] at hprod
  simp only [Fintype.card_fin,
    show (1:ℝ) - ((↑(4:ℕ) : ℝ)-1) * (1/3) = 0 by norm_num,
    ENNReal.rpow_zero, one_mul] at hprod
  have huInt : IntegrableOn (fun x ↦ u x ^ 4) Q := (hu.pow 4).integrableOn_Icc (μ := volume)
  have hu0 : ∀ᵐ x ∂(volume.restrict Q), 0 ≤ u x ^ 4 :=
    Eventually.of_forall fun _ ↦ by positivity
  have hbound :
      ENNReal.ofReal (∫ x in Q, u x ^ 4) ≤ ENNReal.ofReal (∫ x in Q, m x) ^ (1+1/3 : ℝ) := by
    rw [hmInt, ofReal_integral_eq_lintegral_ofReal huInt hu0]
    refine le_trans ?_ hprod
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    calc
      _ = ∏ _i : Fin 4, ENNReal.ofReal |u x| := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (abs_nonneg _), (by decide : Even 4).pow_abs]
      _ ≤ _ := Finset.prod_le_prod fun i _ ↦ hline _ hx i
  have hm' : ∀ᵐ x ∂(volume.restrict Q), 0 ≤ m x :=
    (ae_restrict_mem measurableSet_Icc).mono hm0
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_pow (integral_nonneg_of_ae hu0), ENNReal.ofReal_pow (integral_nonneg_of_ae hm')]
  calc
    _ ≤ (ENNReal.ofReal (∫ x in Q, m x) ^ (1+1/3 : ℝ)) ^ 3 :=
      pow_le_pow_left' hbound _
    _ = _ := by
      rw [← ENNReal.rpow_mul_natCast,
        show (1 + 1/3 : ℝ) * (↑(3:ℕ)) = ↑(4:ℕ) by norm_num,
        ENNReal.rpow_natCast]

private lemma cauchy {A B C : (Fin 4 → ℝ) → ℝ}
    (ha : ContinuousOn A Q) (hb : ContinuousOn B Q) (hc : ContinuousOn C Q)
    (h : ∀ x ∈ Q, ∀ t, 0 ≤ A x * (t*t) + B x * t + C x) :
    (∫ x in Q, B x)^2 ≤ 4 * (∫ x in Q, A x) * (∫ x in Q, C x) := by
  have h' : discrim (∫ x in Q, A x) (∫ x in Q, B x) (∫ x in Q, C x) ≤ 0 := by
    apply discrim_le_zero
    intro t
    rw [← integral_mul_const, ← integral_mul_const,
      ← integral_add, ← integral_add]
    · exact setIntegral_nonneg measurableSet_Icc (fun x hx ↦ h x hx t)
    all_goals exact ContinuousOn.integrableOn_Icc (by fun_prop)
  unfold discrim at h'
  linarith

public theorem cube_sobolev
    {u e : (Fin 4 → ℝ) → ℝ}
    (hu : ∀ x ∈ Q, ContDiffAt ℝ 1 u x)
    (he : ContinuousOn e Q)
    (hb : ∀ x ∈ Q, u x ^ 2 ≤ e x ∧
      ∀ i, (fderiv ℝ u x (Pi.single i 1))^2 ≤ e x) :
    (∫ x in Q, u x ^ 4) ≤ 256 * (∫ x in Q, e x)^2 := by
  have hu' : ContinuousOn u Q := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  let m := fun x ↦ 4 * (u x ^ 2 * √(e x))
  have hm : ContinuousOn m Q := by unfold m; fun_prop
  have hgrid := grid hu' hm (fun x _ ↦ by unfold m; positivity)
    (fun _ hx i ↦ line_bound hu he hb hx i)
  have hc := cauchy
    (A := fun x ↦ 4 * u x ^ 4) (by fun_prop) hm he
    (by
      intro x hx t
      have he0 : 0 ≤ e x := (sq_nonneg _).trans (hb x hx).1
      dsimp only [m]
      calc
        0 ≤ (2 * u x ^ 2 * t + √(e x))^2 := sq_nonneg _
        _ = _ := by linear_combination Real.sq_sqrt he0)
  rw [integral_const_mul 4 (fun x ↦ u x ^ 4)] at hc
  rcases le_or_gt (∫ x in Q, u x ^ 4) 0 with h | h
  · exact h.trans (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  calc
    _ = (∫ x in Q, u x ^ 4)^3 := by ring
    _ ≤ (∫ x in Q, m x)^4 := hgrid
    _ = ((∫ x in Q, m x)^2)^2 := by ring
    _ ≤ (4 * (4 * ∫ x in Q, u x ^ 4) * (∫ x in Q, e x))^2 := by gcongr
    _ = _ := by ring

end Yamabe.Surgery.SectorEstimates

end
end OAI

namespace OAI

/-!
# Moving the cube inequality through a chart

The image of a cube (including the boundary) has controlled Sobolev
constant if we know speed bounds and a volume scaling. We do not
require injectivity on the boundary.
-/

noncomputable section
namespace Yamabe.Surgery.SectorEstimates
open Set Filter MeasureTheory Manifolds

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

local notation "QSpace" => Fin 4 → ℝ
local notation "Q" => Icc (0 : Fin 4 → ℝ) 1

public structure CubeMap (g : Riemannian X) (u : (QSpace) → X) (J L : ℝ) : Prop where
  sa (x : QSpace) : x ∈ Q → SmoothAt 1 u x
  injective : InjOn u (interior Q)
  den (x : QSpace) : x ∈ Q → Gram.density (g (u x)) (diff u x) = J
  speed (x : QSpace) : x ∈ Q → ∀ i,
    g (u x) (diff u x (Pi.single i 1)) (diff u x (Pi.single i 1)) ≤ L

namespace CubeMap
variable {g : Riemannian X} {u : (QSpace) → X} {J L : ℝ}
  (h : CubeMap g u J L)
include h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
private lemma continuousOn : ContinuousOn u Q :=
  fun x hx ↦ (h.sa x hx).continuousAt.continuousWithinAt

omit [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    [Boundaryless X] in
public lemma measurableSet : MeasurableSet (u '' Q) :=
  (isCompact_Icc.image_of_continuousOn h.continuousOn).measurableSet

variable (hg : Riemannian.SmoothMetric ⊤ g)
include hg

omit [CompactSpace X] [Boundaryless X] in
private lemma change_variables (F : X → ℝ) :
    ∫ p in u '' Q, F p ∂g.volumeMeasure = J * ∫ x in Q, F (u x) := by
  have hc : ChangeOfVariables volume g.volumeMeasure u (interior Q) (fun _ ↦ J) := by
    have hso : SmoothOn 1 u (interior Q) := fun _ hx ↦ (h.sa _ (interior_subset hx)).smoothWithin
    have hro : Riemannian.SmoothMetricOn 0 g (u '' interior Q) := (hg.of_le le_top).smoothFiberMetricOn
    apply (Riemannian.cov_fin Rn.finrank (uniqueDiffOnLeaves_of_isOpen isOpen_interior)
      isOpen_interior.measurableSet hso h.injective hro).congr_weight
    intro x hx
    dsimp only
    rw [diffWithin_of_mem _ (isOpen_interior.mem_nhds hx)]
    exact h.den _ (interior_subset hx)
  have hae : interior Q =ᵐ[volume] Q := by
    nth_rw 1 [← pi_univ_Icc]
    rw [interior_pi_set finite_univ]
    simp only [interior_Icc]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (f := (0 : Fin 4 → ℝ)) (g := 1)
      (μ := fun _ ↦ volume)
  have hnull : g.volumeMeasure (u '' (Q \ interior Q)) = 0 := by
    exact Riemannian.volumeMeasure_image_null_fin g Rn.finrank (fun x hx ↦ (h.sa x hx.1).smoothWithin)
      ((ae_eq_set.mp hae).2)
  have hae' : u '' Q =ᵐ[g.volumeMeasure] u '' (interior Q) := by
    rw [ae_eq_set, sdiff_eq_empty.mpr (image_mono interior_subset)]
    refine ⟨measure_mono_null ?_ hnull, measure_empty⟩
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x, ⟨hx, fun h ↦ hn ⟨x,h,rfl⟩⟩, rfl⟩
  rw [setIntegral_congr_set hae', ← setIntegral_congr_set hae, hc.integral_image]
  simp [smul_eq_mul, integral_const_mul]

omit [CompactSpace X] [Boundaryless X] in
public lemma volume_image : g.volumeMeasure.real (u '' Q) = J := by
  simpa [Measure.real, Real.volume_Icc_pi] using h.change_variables hg (fun _ ↦ 1)

omit [Boundaryless X] in
public lemma sobolev [IsFiniteMeasure g.volumeMeasure] (hJ : 0 < J) (hL : 1 ≤ L) :
    BoxSobolev g (u '' Q) (256 * L^2 / J) := by
  intro f e hf he hb
  have he0 (p : X) : 0 ≤ e p := (sq_nonneg _).trans (hb p).1
  rw [h.change_variables hg]
  calc
    _ ≤ J * (256 * (∫ x in Q, L * e (u x))^2) := by
      apply mul_le_mul_of_nonneg_left _ hJ.le
      apply cube_sobolev (u := f ∘ u)
      · exact fun x hx ↦ ((hf _).comp (h.sa x hx)).contDiffAt
      · exact continuousOn_const.mul (he.comp_continuousOn h.continuousOn)
      · intro x hx
        constructor
        · exact (hb (u x)).1.trans (le_mul_of_one_le_left (he0 _) hL)
        · intro i
          rw [← diff_selfModel, diff_comp (hf _) (h.sa x hx)]
          exact ((hb (u x)).2 _).trans
            (mul_le_mul_of_nonneg_right (h.speed x hx i) (he0 _))
    _ = (256 * L^2 / J) * (∫ p in u '' Q, e p ∂g.volumeMeasure)^2 := by
      rw [h.change_variables hg, integral_const_mul]
      field_simp
    _ ≤ _ := by
      have hint : Integrable e g.volumeMeasure :=
        he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (integral_nonneg he0)
          (setIntegral_le_integral hint (Eventually.of_forall he0)) _)
        (by positivity)

end CubeMap
end Yamabe.Surgery.SectorEstimates

end

end OAI
