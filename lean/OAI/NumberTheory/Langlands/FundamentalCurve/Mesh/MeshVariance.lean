module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Upgrade sector means to pointwise values by square-length energy. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
open Finset MeasureTheory Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X]

structure Twin (μ : Measure X) (z : X → Y) (f : X → ℝ) (g : Y → ℝ) : Prop where
  left : Continuous f
  right : Continuous g
  weighted {w : Y → ℝ} (hw : Continuous w) :
    ∫ x, w (z x) * (f x - g (z x)) ∂μ = 0

variable [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {z : X → Y}

private theorem integ {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem twin [MeasurableSpace Y] [BorelSpace Y] (hz : Continuous z)
    {f : X → ℝ} {g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ff : ∀ x, 0 ≤ f x) (gg : ∀ y, 0 ≤ g y)
    (set : ∀ S : Set Y, MeasurableSet S →
      ∫ x in z ⁻¹' S, f x ∂μ = ∫ x in z ⁻¹' S, g (z x) ∂μ) :
    Twin μ z f g := by
  refine ⟨hf,hg,fun {w} hw => ?_⟩
  let ν (f : X → ℝ) := (μ.withDensity (fun x => ENNReal.ofReal (f x))).map z
  have e : ν f = ν (fun x => g (z x)) := by
    ext S m
    simp only [ν, Measure.map_apply hz.measurable m, withDensity_apply _ (hz.measurable m)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integ hf).restrict (Eventually.of_forall ff),
        ← ofReal_integral_eq_lintegral_ofReal (integ (hg.comp' hz)).restrict
          (Eventually.of_forall (fun x => gg (z x)))]
    exact congrArg ENNReal.ofReal (set S m)
  have a {k : X → ℝ} (hk : Continuous k) (kn : ∀ x, 0 ≤ k x) :
      ∫ x, w (z x) * k x ∂μ = ∫ y, w y ∂ν k := by
    unfold ν
    rw [integral_map hz.measurable.aemeasurable hw.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp; rw [ENNReal.toReal_ofReal (kn _), mul_comm])
  simp only [mul_sub]
  rw [integral_sub, a hf ff, a (hg.comp' hz) (fun x => gg _), e, sub_self]
  · exact integ ((hw.comp hz).mul hf)
  · exact integ ((hw.comp hz).mul (hg.comp' hz))

theorem Twin.sub (hz : Continuous z) {f f' : X → ℝ} {g g' : Y → ℝ}
    (h : Twin μ z f g) (k : Twin μ z f' g') :
    Twin μ z (fun x => f x - f' x) (fun y => g y - g' y) where
  left := h.left.sub k.left
  right := h.right.sub k.right
  weighted hw := by
    simp_rw [sub_sub_sub_comm (f _) (f' _), mul_sub _ (f _ - _) _]
    rw [integral_sub, h.weighted hw, k.weighted hw, sub_self]
    · exact integ ((hw.comp hz).mul (h.left.sub (h.right.comp hz)))
    · exact integ ((hw.comp hz).mul (k.left.sub (k.right.comp hz)))

theorem variance [μ.IsOpenPosMeasure] (hz : Continuous z)
    {f : X → ℝ → ℝ} {g : Y → ℝ → ℝ} {s M : ℝ} {H : X → ℝ} {K : Y → ℝ}
    (h : ∀ x, Tight s M (f x) (H x)) (k : ∀ y, Tight s M (g y) (K y))
    (t : ∀ r, Twin μ z (fun x => f x r) (fun y => g y r)) (t₂ : Twin μ z H K)
    (x : X) :
    f x s = g (z x) s := by
  let D x := (f x s - g (z x) s)^2
  have dn : 0 ≤ D := fun _ => sq_nonneg _
  have dc : Continuous D := ((t _).left.sub ((t _).right.comp hz)).pow 2
  suffices d : ∫ x, D x ∂μ ≤ 0 by
    have r := (integral_eq_zero_iff_of_nonneg dn (integ dc)).mp
      (le_antisymm d (integral_nonneg dn))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (congrFun (Measure.eq_of_ae_eq r dc continuous_const) x))
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (s^2*M^2)).mul_const 2).const_mul
    (μ.real Set.univ)
  rw [zero_mul, mul_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  let c := s^2*M^2/n*2
  let a x := s * (H x - K (z x))
  let b i x := 2 * n * rise s n (g (z x)) i * (rise s n (f x) i - rise s n (g (z x)) i)
  have ai : Integrable a μ :=
    integ (continuous_const.mul (t₂.left.sub (t₂.right.comp hz)))
  have rise_t i : Twin μ z (fun x => rise s n (f x) i) (fun y => rise s n (g y) i) :=
    (t _).sub hz (t _)
  have bi i : Integrable (b i) μ :=
    integ ((continuous_const.mul ((rise_t i).right.comp hz)).mul
      ((rise_t i).left.sub ((rise_t i).right.comp hz)))
  have inc : D ≤ fun x => (c + a x) - ∑ i ∈ range n, b i x :=
    fun x => (h x).cross (k _) hn
  have av : ∫ x, a x ∂μ = 0 := t₂.weighted continuous_const
  have bv i : ∫ x, b i x ∂μ = 0 :=
    (rise_t i).weighted (continuous_const.mul (rise_t i).right)
  have ci : Integrable (fun x => c + a x) μ := (integrable_const _).add ai
  have si := integrable_finsetSum (range n) (fun i _ => bi i)
  apply (integral_mono (integ dc) (ci.sub' si) inc).trans
  rw [integral_sub ci si, integral_finsetSum _ (fun i _ => bi i),
    integral_add (integrable_const _) ai, av, integral_const]
  simp only [bv, sum_const_zero, sub_zero, add_zero]
  exact le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
