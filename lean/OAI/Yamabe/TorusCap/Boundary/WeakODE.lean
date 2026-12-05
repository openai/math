module

public import OAI.Yamabe.Sobolev.HartleyDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Sobolev.CoefficientPair
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Sobolev.Hartley
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace OAI

/-!
# Recovering Banach ODEs from weak tests

For families over a topological space, prove joint continuity and
strong time derivatives, starting with the equation tested on a
separating family at a dense set of parameters. Also provides `derivative_pair`
for parameter derivatives of Hartley coefficients.
-/

public section

namespace Yamabe.TorusCap.Boundary.Compactness

open Set Filter Topology

variable {P E F ι : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem joint
    {a b : ℝ} {d : Set P} (hd : Dense d)
    (f g : P × ℝ → F)
    (hh : ∀ t ∈ Icc a b, Continuous (fun p => f (p, t)))
    (hg : ∃ C : ℝ, ∀ p ∈ d, ∀ t ∈ Icc a b, ‖g (p, t)‖ ≤ C)
    (hder : ∀ p ∈ d, ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun s => f (p, s)) (g (p, t)) (Icc a b) t) :
    ContinuousOn f (univ ×ˢ Icc a b) := by
  obtain ⟨C, hC⟩ := hg
  have lip (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (p : P) :
      ‖f (p, y) - f (p, x)‖ ≤ C * ‖y - x‖ := by
    have hclosed := isClosed_le ((hh y hy).sub (hh x hx)).norm
      (continuous_const (y := C * ‖y - x‖))
    refine closure_minimal ?_ hclosed (hd p)
    intro q hq
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hder q hq) (hC q hq) hx hy
  rintro ⟨p, t⟩ hpt
  let s := (univ : Set P) ×ˢ Icc a b
  have h0 : Tendsto (fun z => f z - f (z.1, t)) (𝓝[s] (p, t)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : P × ℝ => C * ‖z.2 - t‖) ?_ ?_

    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact lip t z.2 hpt.2 hz.2 z.1
    · have hc : Continuous (fun z : P × ℝ => C * ‖z.2 - t‖) := by fun_prop
      simpa using (hc.tendsto (p, t)).mono_left (nhdsWithin_le_nhds (s := s))
  have h1 : Tendsto (fun z => f (z.1, t)) (𝓝[s] (p, t)) (𝓝 (f (p, t))) :=
    ((hh t hpt.2).comp continuous_fst).continuousWithinAt
  simpa [s, ContinuousWithinAt] using h0.add h1

/-- Joint continuity from horizontal continuity, compact containment,
and a bounded weak vertical derivative over dense parameters. -/
theorem joint_of_weak
    {a b : ℝ} {d : Set P} (hd : Dense d)
    (L : ι → E →L[ℝ] F) (sep : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (f g : P × ℝ → E)
    (hh : ∀ t ∈ Icc a b, Continuous (fun p => f (p, t)))
    (hk : ∃ K : Set E, IsCompact K ∧ ∀ p, ∀ t ∈ Icc a b, f (p, t) ∈ K)
    (hg : ∃ C : ℝ, ∀ p ∈ d, ∀ t ∈ Icc a b, ‖g (p, t)‖ ≤ C)
    (hder : ∀ i, ∀ p ∈ d, ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun s => L i (f (p, s))) (L i (g (p, t))) (Icc a b) t) :
    ContinuousOn f (univ ×ˢ Icc a b) := by
  obtain ⟨K, hK, hmem⟩ := hk
  obtain ⟨C, hC⟩ := hg
  have weak (i : ι) : ContinuousOn (fun z => L i (f z)) (univ ×ˢ Icc a b) := by
    refine joint hd _ (fun z => L i (g z))
      (fun t ht => (L i).continuous.comp (hh t ht)) ?_ (hder i)
    exact ⟨‖L i‖ * C, fun p hp t ht => ((L i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC p hp t ht) (norm_nonneg _))⟩
  let U := (univ : Set P) ×ˢ Icc a b
  let fK (z : U) : K := ⟨f z, hmem _ _ z.property.2⟩
  let encode (x : K) (i : ι) := L i (x : E)
  have hc : Continuous encode := continuous_pi (fun i =>
    (L i).continuous.comp continuous_subtype_val)
  have hi : Function.Injective encode := fun x y h =>
    Subtype.ext (sep _ _ (fun i => congrFun h i))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hind : IsInducing encode := (hc.isClosedEmbedding hi).isEmbedding.isInducing
  have hfk : Continuous fK :=
    hind.continuous_iff.mpr (continuous_pi (fun i =>
      continuousOn_iff_continuous_domRestrict.mp (weak i)))
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp hfk)

/-- Upgrade weak vertical derivatives at dense parameters to genuine
derivatives at all parameters when both sides are jointly continuous. -/
theorem derivative_of_weak [CompleteSpace E]
    {a b : ℝ} {d : Set P} (hd : Dense d)
    (L : ι → E →L[ℝ] F) (sep : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (f g : P × ℝ → E)
    (hf : ContinuousOn f (univ ×ˢ Icc a b))
    (hg : ContinuousOn g (univ ×ˢ Icc a b))
    (hder : ∀ i, ∀ p ∈ d, ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun s => L i (f (p, s))) (L i (g (p, t))) (Icc a b) t)
    (p : P) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => f (p, s)) (g (p, t)) (Icc a b) t := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha := left_mem_Icc.mpr hab
  let g' (q : P) (x : ℝ) := g (q, projIcc a b hab x)
  have hgc : Continuous (Function.uncurry g') :=
    hg.comp_continuous
      (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      (fun z => ⟨mem_univ _, (projIcc a b hab z.2).property⟩)
  have hfh (x) (hx : x ∈ Icc a b) : Continuous (fun q => f (q, x)) :=
    hf.comp_continuous (continuous_id.prodMk continuous_const)
      (fun q => ⟨mem_univ _, hx⟩)
  let v (q : P) (x : ℝ) := f (q, a) + ∫ y in a..x, g' q y

  have hvh (x : ℝ) : Continuous (fun q => v q x) :=
    (hfh a ha).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc _ _)
  have dvd (q : P) (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (v q) (g (q, x)) (Icc a b) x := by
    have hq : Continuous (g' q) := hgc.comp (continuous_const.prodMk continuous_id)
    have he : g' q x = g (q, x) := by simp [g', projIcc_of_mem hab hx]
    rw [← he]
    exact ((intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable _ _) (hq.stronglyMeasurableAtFilter _ _)
      hq.continuousAt).const_add _).hasDerivWithinAt
  have heq (x) (hx : x ∈ Icc a b) : f (p, x) = v p x := by
    refine closure_minimal ?_ (isClosed_eq (hfh x hx) (hvh x)) (hd p)
    intro q hq
    refine sep _ _ ?_
    intro i
    let r y := L i (f (q, y)) - L i (v q y)
    have hra : r a = 0 := by simp [r, v]
    have hrd (y) (hy : y ∈ Icc a b) : HasDerivWithinAt r 0 (Icc a b) y := by
      have h := (hder i q hq y hy).sub
        ((L i).hasFDerivAt.comp_hasDerivWithinAt y (dvd q y hy))
      rw [sub_self] at h
      exact h
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) (f' := fun _ => 0) hrd (by simp) ha hx

    rw [hra, sub_zero, zero_mul, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  exact (dvd p t ht).congr heq (heq t ht)

open Yamabe.Sobolev

/-- Differentiate a Hartley coefficient along the time interval. -/
private theorem derivative_cf [CompleteSpace E] [Fintype ι]
    {a b : ℝ} {f g : ℝ → UnitAddTorus ι → E}
    (hf : ContinuousOn (Function.uncurry f) (Ico a b ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ))
    (hd : ∀ s ∈ Ico a b, ∀ y, HasDerivWithinAt
      (fun t => f t y) (g s y) (Ico a b) s)
    (k : ι → ℤ) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => hartleyCoefficient (f s) k) (hartleyCoefficient (g t) k) (Ico a b) t := by
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hts : t ∈ Icc a c := ⟨ht.1, htc.le⟩
  have hac := ht.1.trans htc.le
  have sub : Icc a c ⊆ Ico a b := fun x hx => ⟨hx.1, hx.2.trans_lt hcb⟩
  have lift {v : ℝ → UnitAddTorus ι → E}
      (hv : ContinuousOn (Function.uncurry v) (Ico a b ×ˢ univ)) :
      ∃ V : ℝ → C(UnitAddTorus ι, E),
      Continuous V ∧ ∀ s ∈ Icc a c, ⇑(V s) = v s := by
    let V (s : ℝ) : C(UnitAddTorus ι, E) :=
      ⟨v (projIcc a c hac s), hv.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨sub (projIcc a c hac s).property, mem_univ _⟩)⟩
    refine ⟨V, ContinuousMap.continuous_of_continuous_uncurry _ ?_, ?_⟩
    · exact hv.comp_continuous
        (((continuous_subtype_val.comp (continuous_projIcc (h := hac))).comp
          continuous_fst).prodMk continuous_snd)
        (fun z => ⟨sub (projIcc a c hac z.1).property, mem_univ _⟩)
    · intro s hs
      change v _ = _
      rw [projIcc_of_mem hac hs]
  obtain ⟨u, hu, huv⟩ := lift hf
  obtain ⟨v, hv, hvg⟩ := lift hg
  have hdu : HasDerivWithinAt u (v t) (Icc a c) t := by
    refine derivative_of_weak (P := Unit) dense_univ
      (ContinuousMap.evalCLM ℝ) (fun x y h => ContinuousMap.ext h)
      (fun z => u z.2) (fun z => v z.2)
      (hu.comp continuous_snd).continuousOn
      (hv.comp continuous_snd).continuousOn ?_ () t hts
    intro y _ _ s hs
    have he (x) (hx : x ∈ Icc a c) : u x y = f x y := congrFun (huv x hx) y
    change HasDerivWithinAt (fun x => u x y) (v s y) (Icc a c) s
    rw [hvg s hs]
    exact ((hd s (sub hs) y).mono sub).congr he (he s hs)
  have hcf := (cfL k).hasFDerivAt.comp_hasDerivWithinAt t hdu
  rw [cfL_apply, hvg t hts] at hcf
  have he (x) (hx : x ∈ Icc a c) : hartleyCoefficient (f x) k = cfL k (u x) := by
    rw [cfL_apply, huv x hx]
  refine (hcf.congr he (he t hts)).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htc)] with x hx hx'
  exact ⟨hx.1, le_of_lt hx'⟩

open Manifolds

private theorem continuous_derivative
    {X : Type*} [TopologicalSpace X] [Space X]
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {f g : ℝ → X → E}
    (hf : SmoothOn 1 (Function.uncurry f) (s ×ˢ univ))
    (hd : ∀ t ∈ s, ∀ y, HasDerivWithinAt (fun x => f x y) (g t y) s t) :
    ContinuousOn (Function.uncurry g) (s ×ˢ univ) := by
  have hf' : SmoothOn 1 (fun z : X × ℝ => f z.2 z.1) (univ ×ˢ s) :=
    hf.comp (smoothOn_snd.prodMk smoothOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  have he (y : X) : (Prod.mk y ⁻¹' (univ ×ˢ s) : Set ℝ) = s := by ext; simp
  have hdf : SmoothOn 0 (fun z : X × ℝ => fderivWithin ℝ (fun t => f t z.1) s z.2)
      (univ ×ˢ s) := by
    intro z hz
    simpa only [he] using (hf' z hz).fderivWithin_right (m := 0)
      (by simp) (fun y => by rwa [he]) hz
  have hr := hdf.clm_apply (smoothOn_const (y := (1 : ℝ)))
  refine ((hr.comp (smoothOn_snd.prodMk smoothOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)).congr ?_).continuousOn
  rintro ⟨t, y⟩ hty
  exact ((hd t hty.1 y).derivWithin (hs t hty.1)).symm

/-- Differentiate a Hartley coefficient pair along time. -/
theorem derivative_pair [CompleteSpace E] [Fintype ι]
    {a b : ℝ} {f g : ℝ → UnitAddTorus ι → E}
    (hf : SmoothOn 1 (Function.uncurry f) (Ico a b ×ˢ univ))
    (hd : ∀ s ∈ Ico a b, ∀ y, HasDerivWithinAt
      (fun t => f t y) (g s y) (Ico a b) s)
    (k : ι → ℤ) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => CoefficientPair.mk (hartleyCoefficient (f s) k) (hartleyCoefficient (f s) (-k)))
      (CoefficientPair.mk (hartleyCoefficient (g t) k) (hartleyCoefficient (g t) (-k))) (Ico a b) t := by
  have hg := continuous_derivative (uniqueDiffOn_Ico a b) hf hd
  have h k' := derivative_cf hf.continuousOn hg hd k' ht
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.hasFDerivAt.comp_hasDerivWithinAt t
    ((h k).prodMk (h (-k)))

end Yamabe.TorusCap.Boundary.Compactness

end

end OAI
