module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletPrinciple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Radial tents; Green pairing

Pair a locally Lipschitz f against a radial tent via
logarithmic band coordinates. The inner integral in log radius
reduces to a difference by FTC. Applied to the hole charts, we
get a Green identity for a Solution and any Light field v with
constant values on the holes: indeed one can replace v by a sum
of tents by Spindle's minimum principle.

Cf. PeriodBounds.SurfaceEnergy.DiskEnergy.DiskInsertion's "fraction" on a port; similar log-linear
interpolation on the puffed disk, globally extended.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open SurfaceMetric Metric OAI.NumberTheory.Transcendence.Schanuel
open scoped Real

section Flat

variable {a b d : ℝ}

/-- Falling segment between log-radii a and b. -/
@[expose] def fall (a b : ℝ) (t : ℝ) : ℝ :=
  Set.projIcc 0 1 zero_le_one ((b-t)/(b-a))

lemma fall_ramp (h : a < b) : Ramp (fall a b) a b := by
  refine ⟨h, fun _ => (projIcc ..).prop, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · have : 1 ≤ (b-x)/(b-a) := (one_le_div (by linarith)).mpr (by linarith)
    unfold fall
    rw [projIcc_of_right_le _ this]
  · unfold fall
    rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

lemma fall_deriv (h : a < b) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fall a b) (-1/(b-a)) r := by
  refine (((hasDerivAt_id' r).const_sub b).div_const _).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  have : (b-t)/(b-a) ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr ht.2.le) (by linarith),
    (div_le_one (by linarith)).mpr (sub_le_sub_left ht.1.le _)⟩
  rw [fall, projIcc_of_mem _ this]

lemma fall_lip : LocallyLipschitz (fall a b) :=
  (LipschitzWith.projIcc (zero_le_one' ℝ)).locallyLipschitz.comp
    ((show ContDiff ℝ 1 (fun t => (b-t)/(b-a)) by fun_prop).locallyLipschitz)

@[expose] def tent (a b d : ℝ) (z : ℂ) : ℝ :=
  radial (fall a b) 0 z * d

lemma tent_low (h : a < b) {z : ℂ} (hz : dist z 0 ≤ Real.exp a) : tent a b d z = d := by
  rw [tent, (radiates (fall_ramp h)).low hz, one_mul]

lemma tent_high (h : a < b) {z : ℂ} (hz : Real.exp b ≤ dist z 0) : tent a b d z = 0 := by
  rw [tent, (radiates (fall_ramp h)).high hz, zero_mul]

lemma tent_lip (h : a < b) : LocallyLipschitz (tent a b d) := by
  intro z
  refine LipAt.mul ?_ (LocallyLipschitz.const d z)
  by_cases hz : z = 0
  · exact LipAt.congr (LocallyLipschitz.const _ z)
      ((radiates (fall_ramp h)).inner (by simp [hz, Real.exp_pos]))
  exact LipAt.congr (.comp (fall_lip _) (.smooth ((log_dist_smooth hz).of_le (by simp))))
    (radial_germ hz)

variable {f : ℂ → ℝ}

lemma stitch_inner (A : ℂ →L[ℝ] ℝ) (z : ℂ) (d : ℝ) :
    stitch A (d • innerSL ℝ z) = d * A z := by
  have e := congrArg A (show z.re • (1:ℂ) + z.im • Complex.I = z by simp)
  rw [map_add, map_smul, map_smul] at e
  rw [← e]
  simp [stitch]
  ring

lemma D_tent (a b d : ℝ) (z : ℂ) :
    fderiv ℝ (tent a b d) z = d • fderiv ℝ (radial (fall a b) 0) z := by
  rw [show tent a b d = d • radial (fall a b) 0 by ext; exact mul_comm ..,
    fderiv_const_smul_field]
  rfl

lemma wound (h : a < b) {s t : ℝ} (hs : s ∈ Ioo a b) (hf : DifferentiableAt ℝ f (roll 0 (s,t))) :
    rolled 0 (woven f (tent a b d)) (s,t) =
      (-d/(b-a)) * deriv (f ∘ fun r => roll 0 (r,t)) s := by
  have e := deriv_roll_s 0 t s
  rw [show Complex.exp ⟨s,t⟩ = roll 0 (s,t) by simp [roll]] at e
  have v : HasDerivAt (fall a b) (-1/(b-a)) (Real.log (dist (roll 0 (s,t)) 0)) := by
    rw [roll_dist, Real.log_exp]
    exact fall_deriv h hs
  have nz : roll 0 (s,t) ≠ 0 := dist_pos.mp (by rw [roll_dist]; positivity)
  rw [rolled, woven, (hf.hasFDerivAt.comp_hasDerivAt s e).deriv,
    D_tent, D_radial nz v, roll_dist, sub_zero,
    smul_smul, smul_smul, stitch_inner]
  field_simp

lemma unspool {U : Set ℂ} (h : a < b) (op : IsOpen U)
    (sub : closedBall 0 (Real.exp b) ⊆ U) (hl : LocallyLipschitzOn U f)
    (hi : IntegrableOn (woven f (tent a b d)) (closedBall 0 (Real.exp b))) :
    ∫ z in closedBall 0 (Real.exp b), woven f (tent a b d) z =
      (-d/(b-a)) * ∫ t in Ioc (-π) π, f (roll 0 (b,t)) - f (roll 0 (a,t)) := by
  have inc : band 0 a b ⊆ closedBall 0 (Real.exp b) := fun _ hz => hz.2
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_closedBall.nullMeasurableSet inc _, band_integral,
    strip_measure, integral_prod_symm, ← integral_const_mul]
  · have ae := band_ae (((Fine.lip op hl).mono (inc.trans sub)).diff)
    rw [strip_measure] at ae
    apply integral_congr_ae
    filter_upwards [ae_snd_fst ae] with t ht
    let r s := roll 0 (s,t)
    have cr : ContDiff ℝ 1 r := (roll_smooth.of_le (by simp)).comp (by fun_prop)
    have lip : LocallyLipschitzOn (uIcc a b) (f ∘ r) := by
      refine (lipAt_iff ((op.preimage cr.continuous) : IsOpen (r ⁻¹' U))).mpr ?_ |>.mono ?_
      · intro s hs
        exact ((lipAt_iff op).mp hl _ hs).comp (.smooth cr.contDiffAt)
      · rw [uIcc_of_le h.le]
        intro s hs
        exact sub (mem_closedBall.mpr (by unfold r; rw [roll_dist]; exact Real.exp_le_exp.mpr hs.2))
    obtain ⟨_,lip⟩ := lip.exists_lipschitzOnWith_of_compact isCompact_uIcc
    change _ = _ * ((f ∘ r) b - (f ∘ r) a)
    rw [← lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      intervalIntegral.integral_of_le h.le, ← integral_const_mul]
    have ioo : ∀ᵐ s ∂volume.restrict (Ioc a b), s ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    exact integral_congr_ae ((ioo.and ht).mono fun s hs => wound h hs.1 hs.2)
  · rw [← strip_measure]
    exact band_integrable.mp (hi.mono_set inc)
  · filter_upwards [(radiates (fall_ramp h)).ae_D_zero (c := 0)] with z hz
    intro hz'
    rw [woven, D_tent, hz hz'.2]
    simp [stitch]

end Flat

-- Compare PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyVariation angle_flux
lemma meridian (f : Circle → ℝ) :
    ∫ t in Ioc (-π) π, f (Circle.exp t) = 2 * π * ∫ z, f z ∂OAI.Analysis.Harmonic.circleMeasure := by
  rw [OAI.Analysis.Harmonic.integral_circleMeasure, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  have e := (Circle.periodic_exp.comp f).intervalIntegral_add_eq (-π) 0
  rwa [zero_add, show -π + 2 * π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at e

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsSurface S] {u v : S → ℝ} {p : SurfaceEnergy.Port S} {s : ℝ}

lemma extendL (c : Tile S) {K : Set ℂ} (k : IsCompact K) (sub : K ⊆ c.source)
    {f : ℂ → ℝ} (hl : LocallyLipschitz f) (off : EqOn f 0 Kᶜ) :
    ∃ v : S → ℝ, Lip v ∧ EqOn (v ∘ c) f c.source ∧ EqOn v 0 (c '' K)ᶜ := by
  classical
  let v := c.target.indicator (f ∘ c.symm)
  have e (x) (hx : x ∈ c.target) : v x = f (c.symm x) := indicator_of_mem hx _
  have eq : EqOn v 0 (c '' K)ᶜ := by
    intro x hx
    by_cases m : x ∈ c.target
    · rw [e x m]
      exact off (fun hm => hx ⟨_, hm, c.right_inv m⟩)
    exact indicator_of_notMem m _
  refine ⟨v, ?_, fun z hz => by rw [Function.comp_apply, e _ (c.map_source hz), c.left_inv hz], eq⟩
  intro d
  refine (lipAt_iff d.open_source).mpr fun z hz => ?_
  by_cases ht : d z ∈ c.target
  · exact LipAt.congr (.comp (hl _) (.smooth (((d.analytic_change c hz ht).restrictScalars
      (𝕜 := ℝ)).contDiffAt)))
      (((d.continuousAt hz).eventually (c.open_target.eventually_mem ht)).mono fun _ => e _)
  · have cl := (k.image_of_continuousOn (c.continuousOn.mono sub)).isClosed
    have h : d z ∉ c '' K := by rintro ⟨w,hw,e⟩; exact ht (e ▸ c.map_source (sub hw))
    exact LipAt.congr (LocallyLipschitz.const 0 z)
      ((eq.eventuallyEq_of_mem (cl.isOpen_compl.mem_nhds h)).comp_tendsto (d.continuousAt hz))

omit [IsSurface S] in
lemma roll_read (p : SurfaceEnergy.Port S) (s t : ℝ) :
    p.tile (roll 0 (p.level + s,t)) = p.read s (Circle.exp t) := by
  simp only [Port.read, Port.radius, Port.add, roll, zero_add,
    Complex.mk_eq_add_mul_I, Circle.coe_exp, Complex.exp_add, Complex.ofReal_exp]

variable [CompactSpace S]

lemma plant (hu : Lip u) (hs : 0 < s) (hp : (p.add s).sound)
    {m : ℝ} (hm : EqOn u (fun _ => m) p.disk) (d : ℝ) :
    ∃ v : S → ℝ, Light v ∧ EqOn v (fun _ => d) p.disk ∧ EqOn v 0 (p.add s).diskᶜ ∧
      paired u v = -(d * (2 * π / s * ∫ z, u (p.read s z) - m ∂OAI.Analysis.Harmonic.circleMeasure)) := by
  borelize S
  let c := p.tile
  have h : p.level < p.level + s := by linarith
  have k := isCompact_closedBall (0 : ℂ) (Real.exp (p.level+s))
  obtain ⟨v,hv,e,o⟩ := extendL c k hp (tent_lip (d := d) h)
    (fun _ hz => tent_high h (le_of_lt (lt_of_not_ge hz)))
  refine ⟨v, .lip hv, ?_, o, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (e (hp.base hs.le hz)).trans (tent_low h hz)
  have eq := (Light.lip hu).paired_tile (.lip hv) c k hp (fun _ hz =>
    ⟨0, o.eventuallyEq_of_mem (hp.closed.isOpen_compl.mem_nhds hz)⟩)
  have i := ((Light.lip hu).tile_pair (.lip hv) c k.measurableSet hp).2
  have ae : woven (u ∘ c) (v ∘ c) =ᵐ[volume.restrict _] woven (u ∘ c) (tent _ _ _) :=
    (ae_restrict_mem k.measurableSet).mono fun z hz => by
      rw [woven, woven, (e.eventuallyEq_of_mem (c.open_source.mem_nhds (hp hz))).fderiv_eq]
  rw [eq, integral_congr_ae ae, unspool h c.open_source hp (hu c) (i.integrable.congr ae)]
  have l (t) : p.tile (roll 0 (p.level,t)) = p.read 0 (Circle.exp t) := by
    simpa using roll_read p 0 t
  simp_rw [c, Function.comp_apply, roll_read, l, fun z => hm (p.read_zero_mem z)]
  rw [meridian (fun z => u (p.read s z) - m)]
  ring

variable {ι : Type}

lemma Light.paired_sum (hu : Light u) (w : ι → S → ℝ) (hw : ∀ i, Light (w i)) (t : Finset ι) :
    Light (∑ i ∈ t, w i) ∧ paired u (∑ i ∈ t, w i) = ∑ i ∈ t, paired u (w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero, hu.paired_const 0⟩
  | insert i t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, hu.paired_add (hw i) ih.1, ih.2]
    exact ⟨(hw i).add ih.1,rfl⟩

variable [Finite ι] {P : ι → SurfaceEnergy.Port S} {a b : ι → ℝ}

theorem Solution.pollen (hu : Solution P a u) (hp : Legal P)
    (hv : Light v) (h : ∀ i, EqOn v (fun _ => b i) (P i).disk)
    (hs : 0 < s) (hl : Legal (puff P s)) :
    paired u v = -(∑' i, b i * (2 * π / s * ∫ z, u ((P i).read s z) - a i ∂OAI.Analysis.Harmonic.circleMeasure)) := by
  choose w hw ew o pair using fun i => plant hu.lip hs (hl.sound i) (hu.eq i) (b i)
  let := Fintype.ofFinite ι
  have e := Light.lip hu.lip
  obtain ⟨hw',eq⟩ := e.paired_sum w hw Finset.univ
  have dry : Vanish P (v - ∑ i, w i) := by
    refine ⟨hv.sub hw', fun i x hx => ?_⟩
    rw [Pi.sub_apply, Finset.sum_apply, h i hx, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      ew i hx, sub_self, Pi.zero_apply]
    exact fun j _ ne => o j (disjoint_right.mp (hl.disjoint ne) ((P i).disk_subset_add hs.le hx))
  rw [← sub_add_cancel v (∑ i, w i), e.paired_add dry.1 hw', hu.dry hp dry, zero_add, eq, tsum_fintype]
  simp only [pair, Finset.sum_neg_distrib]

theorem Solution.balance (hu : Solution P a u) (hp : Legal P) (hs : 0 < s)
    (hl : Legal (puff P s)) :
    ∑' i, (∫ z, u ((P i).read s z) - a i ∂OAI.Analysis.Harmonic.circleMeasure) = 0 := by
  have e := (hu.pollen hp (.const 1) (b := fun _ => 1) (fun _ _ _ => rfl) hs hl).symm.trans
    ((Light.lip hu.lip).paired_const 1)
  simp only [one_mul, tsum_mul_left, neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
