module
public import OAI.Yamabe.Localization.ProductPoincare
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Localization.Propagation

open Filter Set MeasureTheory
open scoped Topology

/-!
# Weighted Poincaré on a surface

Here we use open smooth plots in which, around boundary points, the boundary
defining function is the first coordinate up to translation. We do not
depend on the actual implementation of surfaces, charts, etc.; just the
plot properties encoded in `Plot`.
-/

local notation "B" => ℝ × ℝ

/-! ## Rectangles -/

def Axial (F : B → ℝ) (z : B) (weight rhs : ℝ) : Prop :=
  DifferentiableAt ℝ F z ∧ ∀ v : B, v = (1,0) ∨ v = (0,1) →
    (weight * fderiv ℝ F z v)^2 ≤ rhs

lemma Axial.shrink {F : B → ℝ} {z : B} {w w' rhs : ℝ} (h : Axial F z w rhs)
    (hle : |w'| ≤ w) : Axial F z w' rhs :=
  ⟨h.1, fun v hv => (shrunk_deriv hle).trans (h.2 v hv)⟩

lemma Axial.congr {F F' : B → ℝ} {z : B} {w rhs : ℝ} (h : Axial F z w rhs)
    (he : F' =ᶠ[𝓝 z] F) : Axial F' z w rhs := by
  refine ⟨h.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  exact h.2

def RectSpeed (s : Set B) (l A : ℝ) (F E : B → ℝ) : Prop :=
  ∀ z ∈ s, Axial F z (z.1 - l) (A * E z)

lemma rectangle {l r d u A : ℝ} (hx : l < r) (hy : d < u)
    (aspect : u - d ≤ 2 * (r - l)) (hA : 0 ≤ A) :
    let s := Ioo l r ×ˢ Ioo d u
    HasPoincare (volume.restrict s) (RectSpeed s l A) := by
  let I := Ioo l r
  let J := Ioo d u
  let μ := volume.restrict I
  let ν := volume.restrict J
  have heq : volume.restrict (I ×ˢ J) = μ.prod ν := (Measure.prod_restrict _ _).symm
  change HasPoincare (volume.restrict (I ×ˢ J)) _
  rw [heq]
  let S := Ioo ((l+r)/2) r
  have sub : S ⊆ I := Ioo_subset_Ioo (by linarith only [hx]) le_rfl
  have hc : 0 < μ.real S := by
    rw [Measure.real, show μ = volume.restrict I from rfl,
      Measure.restrict_apply (show MeasurableSet S from measurableSet_Ioo),
      inter_eq_left.mpr sub, Real.volume_Ioo, ENNReal.toReal_ofReal]
    all_goals linarith only [hx]
  refine ⟨2 * (μ.real S)⁻¹ * μ.real univ * (4 * (4*A) + 4 * (16*A)),
    by positivity, ?_⟩
  intro F E reg speed
  refine tensor reg hc (s := S) le_rfl (by positivity) ?_ ?_
  · refine (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)).mono ?_
    intro y hy'
    refine hardy hx (reg.comp (measurable_id'.prodMk measurable_const)) ?_
    intro x hx'
    have h := speed (x,y) ⟨hx',hy'⟩
    have hd : HasDerivAt (fun x => F (x,y)) (fderiv ℝ F (x,y) (1,0)) x :=
      h.1.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact h.2 _ (.inl rfl)
  · refine (ae_restrict_mem (show MeasurableSet S from measurableSet_Ioo)).mono ?_
    intro x hx'
    refine hardy hy (reg.comp (measurable_const.prodMk measurable_id')) ?_
    intro y hy'
    have h := speed (x,y) ⟨sub hx',hy'⟩
    have hd : HasDerivAt (fun y => F (x,y)) (fderiv ℝ F (x,y) (0,1)) y :=
      h.1.hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hle : |(y-d)/4| ≤ x-l := by
      rw [abs_le]
      constructor <;> linarith only [aspect, hx'.1, hy'.1, hy'.2]
    have bound := (h.shrink hle).2 (0,1) (.inr rfl)
    linarith only [bound]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- A usable plot at point φ z0. `b` is the boundary function, positive on
the domain of interest. The `slice` predicate encodes the original weighted
differential inequality. -/
structure Plot (μ : Measure X) (slice : (X → ℝ) → (X → ℝ) → Prop)
    (b : X → ℝ) (φ : B → X) (z0 : B) (O : Set B) (j : B → ℝ) : Prop where
  dom : O ∈ 𝓝 z0
  cont : ContinuousOn φ O
  openImg : ∀ s ⊆ O, IsOpen s → IsOpen (φ '' s)
  jac : ContinuousOn j O
  jac_pos : 0 < j z0
  change : ∀ s ⊆ O, IsOpen s → ∀ (F : X → ℝ), Measurable F →
    (∫ x in φ '' s, F x ∂μ) = ∫ z in s, j z * F (φ z)
  side : 0 < b (φ z0) ∨ ∀ᶠ z in 𝓝 z0, b (φ z) = z.1 - z0.1
  speed : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z in 𝓝 z0, 0 < b (φ z) →
    ∀ f e, Regular f e → slice f e → Axial (f ∘ φ) z (b (φ z)) (A * e (φ z))

open Metric

private lemma rectangle_around {β : B → ℝ} {z0 : B}
    (hc : ContinuousAt β z0)
    (side : 0 < β z0 ∨ ∀ᶠ z in 𝓝 z0, β z = z.1 - z0.1)
    {p : B → Prop} (hp : ∀ᶠ z in 𝓝 z0, p z) :
    ∃ (N : Set B) (l r d u : ℝ), IsOpen N ∧ z0 ∈ N ∧ (∀ z ∈ N, p z) ∧
      l < r ∧ d < u ∧ u - d ≤ 2 * (r - l) ∧
      Ioo l r ×ˢ Ioo d u = N ∩ {z | 0 < β z} ∧ (∀ z ∈ N, z.1 - l ≤ β z) := by
  have step : ∃ a : ℝ, a ≤ z0.1 ∧ ∀ᶠ z in 𝓝 z0,
      (0 < β z ↔ a < z.1) ∧ z.1 - a ≤ β z := by
    rcases side with pos | eq
    · let a := z0.1 - β z0 / 2
      have h : a < z0.1 := by unfold a; linarith only [pos]
      refine ⟨a, h.le, ?_⟩
      have h' : z0.1 - a < β z0 := by unfold a; linarith only [pos]
      filter_upwards [hc.eventually (lt_mem_nhds pos),
        continuous_fst.continuousAt.eventually (lt_mem_nhds h),
        (continuous_fst.continuousAt.sub_const a).eventually_lt hc h']
        with z hz hz' hz''
      exact ⟨iff_of_true hz hz', hz''.le⟩
    · refine ⟨z0.1, le_rfl, ?_⟩
      filter_upwards [eq] with z hz
      rw [hz]
      exact ⟨sub_pos, le_rfl⟩
  obtain ⟨a, ha, hs⟩ := step
  obtain ⟨δ, hd, hball⟩ := Metric.mem_nhds_iff.mp (hp.and hs)
  let L := z0.1 - δ
  let R := z0.1 + δ
  let D := z0.2 - δ
  let U := z0.2 + δ
  let N := Ioo L R ×ˢ Ioo D U
  have e : N = ball z0 δ := by simpa [Real.ball_eq_Ioo] using ball_prod_same z0.1 z0.2 δ
  rw [← e] at hball
  have hmax : max a L ≤ z0.1 :=
    max_le ha (sub_le_self _ hd.le)
  refine ⟨N, max a L, R, D, U, isOpen_Ioo.prod isOpen_Ioo, e.symm ▸ mem_ball_self hd,
    fun z hz => (hball hz).1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold R; linarith only [hd, hmax]
  · unfold D U; linarith only [hd]
  · unfold D U R; linarith only [hmax]
  · ext z
    constructor
    · rintro ⟨⟨hl, hr⟩, hy⟩
      have hz : z ∈ N := ⟨⟨(max_lt_iff.mp hl).2, hr⟩, hy⟩
      exact ⟨hz, (hball hz).2.1.mpr (max_lt_iff.mp hl).1⟩
    · rintro ⟨hz, hβ⟩
      exact ⟨⟨max_lt ((hball hz).2.1.mp hβ) hz.1.1, hz.1.2⟩, hz.2⟩
  · intro z hz
    exact (sub_le_sub_left (le_max_left a L) _).trans (hball hz).2.2

variable {μ : Measure X} {slice : (X → ℝ) → (X → ℝ) → Prop}
  {b : X → ℝ} {φ : B → X} {z0 : B} {O : Set B} {j : B → ℝ}

private lemma compare_integrals
    (plot : Plot μ slice b φ z0 O j)
    {S : Set B} {m M : ℝ} (sub : S ⊆ O) (hS : IsOpen S)
    (hm : 0 < m) (bounds : ∀ z ∈ S, m ≤ j z ∧ j z ≤ M)
    {G : X → ℝ} (mg : Measurable G) (ng : ∀ x, 0 ≤ G x)
    {H : B → ℝ} (hi : Integrable H (volume.restrict S))
    (eq : ∀ z ∈ S, H z = G (φ z)) :
    m * (∫ z in S, H z) ≤ (∫ x in φ '' S, G x ∂μ) ∧
      (∫ x in φ '' S, G x ∂μ) ≤ M * ∫ z in S, H z := by
  rw [plot.change S sub hS G mg,
    show (∫ z in S, j z * G (φ z)) = ∫ z in S, j z * H z from
      setIntegral_congr_fun hS.measurableSet (fun z hz => by rw [eq z hz]),
    ← integral_const_mul, ← integral_const_mul]
  have hj : Integrable (fun z => j z * H z) (volume.restrict S) := by
    refine hi.bdd_mul ((plot.jac.mono sub).aestronglyMeasurable hS.measurableSet) (c := M) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    rw [Real.norm_of_nonneg (hm.le.trans (bounds z hz).1)]
    exact (bounds z hz).2
  constructor
  · refine integral_mono_ae (hi.const_mul _) hj ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_right (bounds z hz).1 (by rw [eq z hz]; exact ng _)
  · refine integral_mono_ae hj (hi.const_mul _) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_right (bounds z hz).2 (by rw [eq z hz]; exact ng _)

variable [BorelSpace X] {U : Set X}

private lemma patch_of_rectangle
    (plot : Plot μ slice b φ z0 O j)
    [IsFiniteMeasure (μ.restrict U)]
    {W : Set X} (ow : IsOpen W)
    {S : Set B} [IsFiniteMeasure (volume.restrict S)]
    {m M : ℝ} (sub : S ⊆ O) (hS : IsOpen S)
    (hm : 0 < m) (hM : 0 ≤ M) (bounds : ∀ z ∈ S, m ≤ j z ∧ j z ≤ M)
    (image : φ '' S = W ∩ U)
    {l A : ℝ}
    (speed : ∀ z ∈ S, ∀ f e, Regular f e → slice f e →
      Axial (f ∘ φ) z (z.1 - l) (A * e (φ z)))
    (rect : HasPoincare (volume.restrict S) (RectSpeed S l A)) :
    OnPatch (μ.restrict U) slice W := by
  classical
  let ψ := S.piecewise φ (fun _ => φ z0)
  have eq : ∀ z ∈ S, ψ z = φ z := fun z hz => ite_eq_left hz
  have meas : Measurable ψ :=
    (plot.cont.mono sub).measurable_piecewise continuousOn_const hS.measurableSet
  obtain ⟨K, hK, rect⟩ := rect
  refine ⟨M * K * m⁻¹, by positivity, ?_⟩
  intro f e reg slice_ok
  have pr := reg.comp meas
  have good : RectSpeed S l A (f ∘ ψ) (e ∘ ψ) := by
    intro z hz
    rw [Function.comp_apply, eq z hz]
    refine (speed z hz f e reg slice_ok).congr ?_
    exact (eventually_mem_set.mpr (hS.mem_nhds hz)).mono
      (fun y hy => congrArg f (eq y hy))
  obtain ⟨a, ha⟩ := rect _ _ pr good
  have energy := (compare_integrals plot sub hS hm bounds reg.me reg.nonneg pr.int
    (fun z hz => congrArg _ (eq z hz))).1
  have rewrite : (μ.restrict U).restrict W = μ.restrict (φ '' S) := by
    rw [Measure.restrict_restrict ow.measurableSet, image]
  rw [← rewrite] at energy
  have lower : (∫ z in S, e (ψ z)) ≤ m⁻¹ * ∫ x in U, e x ∂μ :=
    (le_inv_mul_iff₀ hm).mpr
      (energy.trans (setIntegral_le_integral reg.int (.of_forall reg.nonneg)))
  refine ⟨a, ?_⟩
  rw [rewrite, mul_assoc (M*K), mul_assoc M]
  refine (compare_integrals plot sub hS hm bounds
    ((reg.mf.sub_const a).pow_const _) (fun _ => sq_nonneg _) (pr.int_sq a)
    (fun z hz => by rw [eq z hz])).2.trans ?_
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left lower hK)) hM

lemma Plot.patch
    (plot : Plot μ slice b φ z0 O j)
    (hb : Continuous b) (hU : U = {x | 0 < b x})
    [IsFiniteMeasure (μ.restrict U)] :
    ∃ W, IsOpen W ∧ φ z0 ∈ W ∧ OnPatch (μ.restrict U) slice W := by
  obtain ⟨A, hA, speed⟩ := plot.speed
  let m := j z0 / 2
  let M := j z0 + 1
  have hm : 0 < m := half_pos plot.jac_pos
  have hM : 0 ≤ M := (add_pos plot.jac_pos zero_lt_one).le
  have bounds : ∀ᶠ z in 𝓝 z0, m ≤ j z ∧ j z ≤ M := by
    have hz : Icc m M ∈ 𝓝 (j z0) :=
      Icc_mem_nhds (half_lt_self plot.jac_pos) (lt_add_of_pos_right _ zero_lt_one)
    exact (plot.jac.continuousAt plot.dom).eventually hz
  obtain ⟨N,l,r,d,u,oN,hz,all,hx,hy,aspect,eq,boundary⟩ :=
    rectangle_around (hb.continuousAt.comp (plot.cont.continuousAt plot.dom))
      plot.side ((eventually_mem_set.mpr plot.dom).and (bounds.and speed))
  let S := Ioo l r ×ˢ Ioo d u
  have nsub : N ⊆ O := fun z hz => (all z hz).1
  have sn : S ⊆ N := by unfold S; rw [eq]; exact inter_subset_left
  have ow := plot.openImg N nsub oN
  have image : φ '' S = φ '' N ∩ U := by
    unfold S
    rw [eq, hU]
    exact image_inter_preimage φ N {x | 0 < b x}
  have : IsFiniteMeasure (volume.restrict S) := by
    change IsFiniteMeasure ((volume.prod volume).restrict (Ioo l r ×ˢ Ioo d u))
    rw [← Measure.prod_restrict]
    infer_instance
  refine ⟨_, ow, mem_image_of_mem _ hz, patch_of_rectangle plot ow
    (sn.trans nsub) (isOpen_Ioo.prod isOpen_Ioo) hm hM
    (fun z h => (all z (sn h)).2.1) image ?_ (rectangle hx hy aspect hA)⟩
  intro z h f e reg sf
  have pos : 0 < b (φ z) := (Set.ext_iff.mp eq z |>.mp h).2
  apply ((all z (sn h)).2.2 pos f e reg sf).shrink
  rw [abs_of_pos (sub_pos.mpr h.1.1)]
  exact boundary z (sn h)

theorem signEstimate_of_plots
    [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hb : Continuous b) (hU : U = {x | 0 < b x})
    (conn : IsConnected (closure U)) (compact : IsCompact (closure U))
    (plots : ∀ x ∈ closure U, ∃ φ z O j, φ z = x ∧ Plot μ slice b φ z O j)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    SignEstimate (μ.restrict U) slice C c := by
  have : IsFiniteMeasure (μ.restrict U) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt compact.measure_lt_top
  have ou : IsOpen U := by rw [hU]; exact isOpen_lt continuous_const hb
  apply signEstimate_of_hasPoincare hC hc
  refine globalize conn compact ?_ ?_ ?_
  · exact (ae_restrict_mem ou.measurableSet).mono (fun _ h => subset_closure h)
  · rintro s os ⟨x,xs,xc⟩
    have pos : 0 < μ.restrict U s := by
      rw [Measure.restrict_apply os.measurableSet]
      exact (os.inter ou).measure_pos μ (_root_.mem_closure_iff.mp xc s os xs)
    exact ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  · intro x hx
    obtain ⟨φ',z,O',j',rfl,plot⟩ := plots x hx
    exact plot.patch hb hU

end Yamabe.Localization.Propagation

end

end

end OAI
