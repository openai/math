module
public import OAI.Yamabe.Localization.PropagationDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Average

namespace OAI

/-!
# Poincaré inequalities for localization

* `tensor`: horizontal and (some) vertical one-factor Poincaré bounds imply a product bound.
* `hardy`, `short_trace`: elementary one-dimensional weighted estimates.
* `signEstimate_of_hasPoincare`: the regular-label estimate for the pair of slit product
  blocks, given ordinary Poincaré on one factor.
* `globalize`: Poincaré is local on a connected compact domain.

All functions are bounded, but the bound is irrelevant in the estimates. Everything is
formulated on the ambient space (whole surface, whole coordinate plane) with domains
implemented by measure restrictions.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Localization.Propagation

open Filter Set MeasureTheory
open scoped Topology

/-! ## Elementary convenience API for pairs of bounded measurable functions -/

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {f e : X → ℝ}

structure Regular (f e : X → ℝ) : Prop where
  mf : Measurable f
  me : Measurable e
  bound : PairBound f e

namespace Regular

lemma nonneg (h : Regular f e) (x : X) : 0 ≤ e x :=
  (h.bound.choose_spec x).2.1

lemma integral_nonneg (h : Regular f e) (μ : Measure X) : 0 ≤ ∫ x, e x ∂μ :=
  MeasureTheory.integral_nonneg h.nonneg

lemma comp (h : Regular f e) {φ : Y → X} (hφ : Measurable φ) :
    Regular (fun y => f (φ y)) (fun y => e (φ y)) where
  mf := h.mf.comp hφ
  me := h.me.comp hφ
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨C, fun y => hC (φ y)⟩

lemma int (h : Regular f e) {μ : Measure X} [IsFiniteMeasure μ] : Integrable e μ := by
  obtain ⟨C, hC⟩ := h.bound
  refine Integrable.of_bound h.me.aestronglyMeasurable C (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (h.nonneg x)]
  exact (hC x).2.2

lemma const (X : Type) [MeasurableSpace X] (a : ℝ) :
    Regular (fun _ : X => a) (fun _ => 0) where
  mf := measurable_const
  me := measurable_const
  bound := ⟨|a|, fun _ => ⟨le_rfl, le_rfl, abs_nonneg _⟩⟩

lemma int_separation (h : Regular f e) {g d : X → ℝ} (k : Regular g d)
    {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (fun x => (f x - g x)^2) μ := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨D, hD⟩ := k.bound
  refine Integrable.of_bound
    ((h.mf.sub k.mf).pow_const 2).aestronglyMeasurable ((C + D)^2)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (hC x).1 (hD x).1)) 2

lemma int_sq (h : Regular f e) (a : ℝ) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (fun x => (f x - a)^2) μ :=
  h.int_separation (const X a)

end Regular

lemma GoodBlock.reg {μ : Measure X} {slice C c} {f e : X × X → ℝ}
    (h : GoodBlock μ slice C c f e) : Regular f e :=
  ⟨h.measurable_f, h.measurable_e, h.bound⟩

/-! ## Integral helpers -/

lemma two_integral_bound {f g h : X → ℝ} {a b : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hf : ∀ x, 0 ≤ f x) (hle : ∀ᵐ x ∂μ, f x ≤ a * g x + b * h x) :
    (∫ x, f x ∂μ) ≤ a * (∫ x, g x ∂μ) + b * ∫ x, h x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul _) (hh.const_mul _)]
  exact integral_mono_of_nonneg (.of_forall hf) ((hg.const_mul _).add (hh.const_mul _)) hle

lemma select_safe [IsFiniteMeasure μ] {F : X → ℝ} {good : X → Prop}
    {c : ℝ} (hc : 0 < c) {s : Set X} (hs : c ≤ μ.real s)
    (hsafe : ∀ᵐ x ∂μ.restrict s, good x)
    (hF : Integrable F μ) (hn : ∀ x, 0 ≤ F x) :
    ∃ x, good x ∧ F x ≤ c⁻¹ * ∫ y, F y ∂μ := by
  have hm : c ≤ (μ.restrict s).real univ := by simpa [Measure.real] using hs
  have h₀ : μ.restrict s ≠ 0 := fun he => (hc.trans_le hm).ne (by simp [he, Measure.real])
  obtain ⟨x, hx, hx'⟩ := exists_notMem_null_le_average h₀ hF.integrableOn (ae_iff.mp hsafe)
  refine ⟨x, not_not.mp hx, hx'.trans ?_⟩
  rw [average_eq, smul_eq_mul]
  exact mul_le_mul (inv_anti₀ hc hm)
    (setIntegral_le_integral hF (.of_forall hn)) (integral_nonneg hn) (by positivity)

lemma tri (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  linarith only [sq_nonneg ((x-y)-(y-z))]

/-! ## Concentration and tensorization -/

/-- Mean square fluctuation at most B. -/
def Concentrated (μ : Measure X) (f : X → ℝ) (B : ℝ) : Prop :=
  ∃ a : ℝ, (∫ x, (f x - a)^2 ∂μ) ≤ B

lemma Concentrated.mono {B C : ℝ}
    (h : Concentrated μ f B) (hle : B ≤ C) : Concentrated μ f C :=
  h.imp (fun _ ha => ha.trans hle)

lemma Concentrated.pairwise [IsFiniteMeasure μ] {B : ℝ}
    (h : Concentrated μ f B) (reg : Regular f e) :
    (∫ x, ∫ y, (f y - f x)^2 ∂μ ∂μ) ≤ 4 * μ.real univ * B := by
  obtain ⟨a, ha⟩ := h
  have h₁ := (reg.comp (measurable_fst (β := X))).int_sq a (μ := μ.prod μ)
  have h₂ := (reg.comp (measurable_snd (α := X))).int_sq a (μ := μ.prod μ)
  let F (z : X × X) := (f z.2 - f z.1)^2
  have hF : Integrable F (μ.prod μ) :=
    (reg.comp measurable_snd).int_separation (reg.comp measurable_fst)
  rw [← integral_prod F hF]
  refine (two_integral_bound (a := 2) (b := 2) h₂ h₁ (fun _ => sq_nonneg _)
    (.of_forall fun z => ?_)).trans ?_
  · rw [sub_sq_comm (f z.1)]
    exact tri ..
  · rw [integral_fun_snd (fun x => (f x - a)^2), integral_fun_fst (fun x => (f x - a)^2),
      smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left ha (measureReal_nonneg (μ := μ) (s := univ))]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {F E : X × Y → ℝ} {c K L : ℝ}

private lemma horizontal (reg : Regular F E)
    (h : ∀ᵐ y ∂ν, Concentrated μ (fun x => F (x,y)) (K * ∫ x, E (x,y) ∂μ)) :
    let cost (x : X) := ∫ y, ∫ z, (F (z,y) - F (x,y))^2 ∂μ ∂ν
    Integrable cost μ ∧
    (∫ x, cost x ∂μ) ≤ 4 * μ.real univ * K * ∫ p, E p ∂μ.prod ν := by
  let D (p : X × Y) := ∫ z, (F (z,p.2) - F p)^2 ∂μ
  have hD : Integrable D (μ.prod ν) := by
    let pr (q : (X × Y) × X) := (q.2, q.1.2)
    have hm : Measurable pr := measurable_snd.prodMk measurable_fst.snd
    exact ((reg.comp hm).int_separation
      (reg.comp measurable_fst) (μ := (μ.prod ν).prod μ)).integral_prod_left
  refine ⟨hD.integral_prod_left, ?_⟩
  rw [← integral_prod D hD, integral_prod_symm D hD,
    integral_prod_symm E reg.int, ← integral_const_mul]
  refine integral_mono_ae hD.integral_prod_right (reg.int.integral_prod_right.const_mul _) ?_
  filter_upwards [h] with y hy
  rw [mul_assoc (4 * _)]
  exact hy.pairwise (reg.comp (measurable_id'.prodMk measurable_const))

/-- Poincaré on a product given horizontal and partial vertical estimates. Horizontal
estimates give an integrated bound on horizontal separation. Choose one good vertical fiber
both low-energy and horizontally well-placed, anchor the constant there, and apply triangle. -/
theorem tensor (reg : Regular F E) (hc : 0 < c) {s : Set X} (hs : c ≤ μ.real s)
    (hL : 0 ≤ L)
    (hh : ∀ᵐ y ∂ν, Concentrated μ (fun x => F (x,y)) (K * ∫ x, E (x,y) ∂μ))
    (hv : ∀ᵐ x ∂μ.restrict s, Concentrated ν (fun y => F (x,y)) (L * ∫ y, E (x,y) ∂ν)) :
    Concentrated (μ.prod ν) F
      (2 * c⁻¹ * μ.real univ * (4 * K + L) * ∫ p, E p ∂μ.prod ν) := by
  let cost (x : X) := ∫ y, ∫ z, (F (z,y) - F (x,y))^2 ∂μ ∂ν
  obtain ⟨hi : Integrable cost μ, hb⟩ := horizontal reg hh
  let m := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let G (x : X) := cost x + m * L * ∫ y, E (x,y) ∂ν
  have hi' := (reg.int (μ := μ.prod ν)).integral_prod_left.const_mul (m * L)
  have hGi : Integrable G μ := hi.add hi'
  have hGn (x : X) : 0 ≤ G x :=
    add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg hm hL) (integral_nonneg fun _ => reg.nonneg _))
  obtain ⟨x, ⟨a, ha⟩, hx⟩ := select_safe hc hs hv hGi hGn
  have aux : (∫ p, (F p - a)^2 ∂μ.prod ν) ≤ 2 * G x := by
    have hm' : Measurable (fun p : X × Y => (x,p.2)) :=
      measurable_const.prodMk measurable_snd
    have h₁ := reg.int_separation (reg.comp hm') (μ := μ.prod ν)
    have h₂ := (reg.comp hm').int_sq a (μ := μ.prod ν)
    refine (two_integral_bound (a := 2) (b := 2) h₁ h₂ (fun _ => sq_nonneg _)
      (.of_forall fun p => tri ..)).trans ?_
    rw [integral_prod_symm _ h₁, integral_fun_snd (fun y => (F (x,y) - a)^2),
      smul_eq_mul]
    change 2 * cost x + 2 * (m * _) ≤ 2 * (cost x + _)
    linarith only [mul_le_mul_of_nonneg_left ha hm]
  refine ⟨a, aux.trans ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans ?_)⟩
  unfold G
  rw [integral_add hi hi', integral_const_mul, ← integral_prod E reg.int]
  change (∫ x, cost x ∂μ) ≤ _ at hb
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hb (le_refl _)) (by positivity)) (by norm_num)) ?_
  dsimp [m]
  exact le_of_eq (by ring)

end

/-! ## One-dimensional weighted estimate

The divergence identity works both for propagation along a short seam
and for weighted Poincaré on a fixed boundary coordinate chart. -/

section

variable {f e : ℝ → ℝ} {a b C : ℝ}

private def flux (f : ℝ → ℝ) (c r t : ℝ) :=
  (t-r) * (f t - c)^2

private lemma flux_deriv {t c r : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (flux f c r) ((f t - c)^2 + 2 * (f t - c) * ((t-r) * deriv f t)) t := by
  have h := hf.hasDerivAt.sub_const c
  unfold flux
  simp only [sq]
  refine (((hasDerivAt_id' t).sub_const r).mul (h.mul h)).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

private lemma flux_estimate (hab : a < b) {c r u v : ℝ}
    (hi : Integrable (fun t => (f t - c)^2) (volume.restrict (Ioo a b)))
    (he : Integrable e (volume.restrict (Ioo a b)))
    (hf : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ ((t-r) * deriv f t)^2 ≤ C * e t)
    (ha : Tendsto (flux f c r) (𝓝[>] a) (𝓝 u))
    (hb : Tendsto (flux f c r) (𝓝[<] b) (𝓝 v)) :
    |v - u - (∫ t in Ioo a b, (f t - c)^2)| ≤
      1/2 * (∫ t in Ioo a b, (f t - c)^2) + 2 * C * ∫ t in Ioo a b, e t := by
  let D := deriv (flux f c r)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      |D t - (f t - c)^2| ≤ 1/2 * (f t - c)^2 + 2 * C * e t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hd, hle⟩ := hf t ht
    rw [show D t = _ from (flux_deriv hd).deriv]
    apply abs_le.mpr
    constructor
    · linarith only [hle, sq_nonneg ((f t-c) + 2*((t-r) * deriv f t))]
    · linarith only [hle, sq_nonneg ((f t-c) - 2*((t-r) * deriv f t))]
  have hD : Integrable D (volume.restrict (Ioo a b)) := by
    refine ((hi.const_mul (3/2)).add (he.const_mul (2*C))).mono'
      (measurable_deriv _).aestronglyMeasurable ?_
    filter_upwards [hbound] with t ht
    change ‖D t‖ ≤ 3/2 * (f t - c)^2 + 2*C * e t
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith only [(abs_le.mp ht).1, sq_nonneg (f t-c)]
    · linarith only [(abs_le.mp ht).2]
  have ne := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (f := flux f c r) (f' := D)
    (fun t ht => (flux_deriv (hf t ht).1).differentiableAt.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hD) ha hb
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at ne
  rw [← ne, ← integral_sub hD hi]
  exact abs_integral_le_integral_abs.trans
    (two_integral_bound hi he (fun _ => abs_nonneg _) hbound)

private lemma flux_center (h : PairBound f e) (c r : ℝ) (s : Set ℝ) :
    Tendsto (flux f c r) (𝓝[s] r) (𝓝 0) := by
  obtain ⟨B, hb⟩ := h
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply squeeze_zero_norm (a := fun t => |t-r| * (B + |c|)^2)
  · intro t
    rw [Real.norm_eq_abs, flux, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hb t).1 le_rfl)) _) (abs_nonneg _)
  · have hi : Tendsto (fun t => t) (𝓝 r) (𝓝 r) := tendsto_id
    simpa using (hi.sub_const r).abs.mul_const ((B + |c|)^2)

lemma shrunk_deriv {x y d : ℝ} (h : |x| ≤ y) : (x * d)^2 ≤ (y * d)^2 := by
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self y))) (sq_nonneg _)

/-- Endpoint trace estimate for seams. -/
lemma short_trace {ρ c w : ℝ} (hρ : 0 < ρ) (bound : PairBound f e)
    (hi : Integrable (fun t => (f t - c)^2) (volume.restrict (Ioo 0 ρ)))
    (he : Integrable e (volume.restrict (Ioo 0 ρ)))
    (hw : Tendsto f (𝓝[>] 0) (𝓝 w))
    (hf : ∀ t ∈ Ioo 0 ρ, DifferentiableAt ℝ f t ∧ (ρ * deriv f t)^2 ≤ C * e t) :
    ρ * (w-c)^2 ≤
      2 * (∫ t in Ioo 0 ρ, (f t - c)^2) + 2 * C * ∫ t in Ioo 0 ρ, e t := by
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := flux_estimate hρ hi he (C := C) (fun t ht' =>
    ⟨(hf t ht').1, (shrunk_deriv (x := t-ρ)
      (show |t-ρ| ≤ ρ from abs_le.mpr (by constructor <;>
        linarith only [ht'.1, ht'.2]))).trans (hf t ht').2⟩)
    ((ht.sub_const _).mul ((hw.sub_const c).pow 2)) (flux_center bound c ρ _)
  have nn : 0 ≤ ∫ t in Ioo 0 ρ, (f t - c)^2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [(abs_le.mp h).2, nn]

private lemma glue_Ioo {d : ℝ} (hl : a < d) (hr : d < b)
    (h₁ : Integrable f (volume.restrict (Ioo a d)))
    (h₂ : Integrable f (volume.restrict (Ioo d b))) :
    (∫ t in Ioo a b, f t) = (∫ t in Ioo a d, f t) + ∫ t in Ioo d b, f t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr h₁)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr h₂)
  rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_of_le (hl.trans hr).le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

/-- One-dimensional Poincaré charging derivatives times boundary distance. -/
lemma hardy (hab : a < b) (reg : Regular f e)
    (hf : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ ((t-a) * deriv f t)^2 ≤ C * e t) :
    Concentrated (volume.restrict (Ioo a b)) f (4 * C * ∫ t in Ioo a b, e t) := by
  let m := (a+b)/2
  have hl : a < m := by dsimp [m]; linarith only [hab]
  have hr : m < b := by dsimp [m]; linarith only [hab]
  have hm (r : ℝ) (s : Set ℝ) : Tendsto (flux f (f m) r) (𝓝[s] m) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    unfold flux
    have ht : Tendsto f (𝓝 m) (𝓝 (f m)) := (hf m ⟨hl,hr⟩).1.continuousAt
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 m)).sub_const r).mul ((ht.sub_const (f m)).pow 2)
  have left := flux_estimate hl (reg.int_sq (f m)) reg.int
    (fun t ht => hf t ⟨ht.1, ht.2.trans hr⟩)
    (flux_center reg.bound _ _ _) (hm a _)
  have hder : ∀ t ∈ Ioo m b, DifferentiableAt ℝ f t ∧ ((t-b) * deriv f t)^2 ≤ C * e t := by
    intro t ht
    obtain ⟨hd, hb⟩ := hf t ⟨hl.trans ht.1, ht.2⟩
    refine ⟨hd, (shrunk_deriv ?_).trans hb⟩
    unfold m at ht
    exact abs_le.mpr (by constructor <;> linarith only [ht.1, ht.2])
  have right := flux_estimate hr (reg.int_sq (f m)) reg.int hder
    (hm b _) (flux_center reg.bound _ _ _)
  refine ⟨f m, ?_⟩
  rw [glue_Ioo hl hr (reg.int_sq _) (reg.int_sq _), glue_Ioo hl hr reg.int reg.int]
  linarith only [(abs_le.mp left).1, (abs_le.mp right).1]

end

/-! ## Coupling the two block means -/

lemma push_estimate {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : X → Y} {F : Y → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : AEMeasurable γ μ)
    (mass : μ.map γ ≤ ENNReal.ofReal C • ν) (hint : Integrable F ν)
    (hn : ∀ y, 0 ≤ F y) :
    Integrable (fun x => F (γ x)) μ ∧ (∫ x, F (γ x) ∂μ) ≤ C * ∫ y, F y ∂ν := by
  have hi := hint.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hj := hi.mono_measure mass
  refine ⟨hj.comp_aemeasurable hm, ?_⟩
  rw [← integral_map hm hj.aestronglyMeasurable]
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using
    integral_mono_measure mass (.of_forall hn) hi

variable {P Z : Type} [MeasurableSpace P] [MeasurableSpace Z]
variable {μ : Measure P} [IsFiniteMeasure μ]
variable {f e g d : P × P → ℝ} {C ρ a b M : ℝ}

/-- Dominate the squared seam trace deviation by a function with bounded integral.
This avoids separately proving trace measurability. -/
private lemma majorant {ν : Measure Z} [IsProbabilityMeasure ν]
    {γ : Z × ℝ → P × P} {w : Z → ℝ}
    (side : GoodSide μ C ρ f e ν γ w) (reg : Regular f e)
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    (ha : (∫ x, (f x - a)^2 ∂μ.prod μ) ≤ M * ∫ x, e x ∂μ.prod μ) :
    ∃ F : Z → ℝ, Integrable F ν ∧
      (∫ z, F z ∂ν) ≤ 2 * C * (M + C) * (∫ x, e x ∂μ.prod μ) ∧
      ∀ᵐ z ∂ν, ρ * (w z - a)^2 ≤ F z := by
  obtain ⟨hfi, hfu⟩ := push_estimate hC side.measurableOn side.mass (reg.int_sq a)
    (fun _ => sq_nonneg _)
  obtain ⟨hei, heu⟩ := push_estimate hC side.measurableOn side.mass reg.int reg.nonneg
  have h₁ := hfi.integral_prod_left.const_mul 2
  have h₂ := hei.integral_prod_left.const_mul (2*C)
  refine ⟨fun z => 2 * (∫ t in Ioo 0 ρ, (f (γ (z,t)) - a)^2) +
    2*C * (∫ t in Ioo 0 ρ, e (γ (z,t))), h₁.add h₂, ?_, ?_⟩
  · rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
      ← integral_prod _ hfi, ← integral_prod _ hei]
    have hn : 0 ≤ 2*C := by positivity
    linarith only [hfu, mul_le_mul_of_nonneg_left ha hC, mul_le_mul_of_nonneg_left heu hn]
  · filter_upwards [side.good, hfi.prod_right_ae, hei.prod_right_ae] with z hz hi he
    obtain ⟨B, hB⟩ := reg.bound
    exact short_trace hρ ⟨B, fun t => hB (γ (z,t))⟩ hi he hz.1 hz.2

lemma GoodBridge.close {s : ℝ} (bridge : GoodBridge μ C ρ f e g d s)
    (hs : s^2 = 1) (rf : Regular f e) (rg : Regular g d)
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    (ha : (∫ x, (f x - a)^2 ∂μ.prod μ) ≤ M * ∫ x, e x ∂μ.prod μ)
    (hb : (∫ x, (g x - b)^2 ∂μ.prod μ) ≤ M * ∫ x, d x ∂μ.prod μ) :
    ρ * (s * a - b)^2 ≤ 4 * C * (M + C) *
      ((∫ x, e x ∂μ.prod μ) + ∫ x, d x ∂μ.prod μ) := by
  obtain ⟨T, mT, ν, γ, γ', w, hp, hf, hg⟩ := bridge
  obtain ⟨F, hFi, hFu, hF⟩ := majorant hf rf hC hρ ha
  obtain ⟨G, hGi, hGu, hG⟩ := majorant hg rg hC hρ hb
  have point : ∀ᵐ z ∂ν, ρ * (s * a - b)^2 ≤ 2 * F z + 2 * G z := by
    filter_upwards [hF, hG] with z hz hz'
    refine (mul_le_mul_of_nonneg_left (tri _ (s*w z) _) hρ.le).trans ?_
    rw [← mul_sub, mul_pow, hs, one_mul, sub_sq_comm a]
    linarith only [hz, hz']
  have h := two_integral_bound hFi hGi
    (fun _ => mul_nonneg hρ.le (sq_nonneg _)) point
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith only [h, hFu, hGu]

variable {slice : (P → ℝ) → (P → ℝ) → Prop} {c : ℝ}

/-- Once a mean is small in absolute terms, the near-zero condition
upgrades the signal squared norm to order of the energy. -/
lemma GoodBlock.bootstrap (block : GoodBlock μ slice C c f e)
    (hC : 0 ≤ C)
    (ha : (∫ x, (f x - a)^2 ∂μ.prod μ) ≤ M * ∫ x, e x ∂μ.prod μ)
    (small : |a| ≤ 1/4) :
    (∫ x, (f x)^2 ∂μ.prod μ) ≤ (4 * M + C) * ∫ x, e x ∂μ.prod μ := by
  have point : ∀ᵐ x ∂μ.prod μ, (f x)^2 ≤ 4 * (f x - a)^2 + C * e x := by
    filter_upwards [block.near_zero] with x hx
    by_cases hl : |f x| ≤ 1/2
    · exact (hx hl).trans (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hC (block.reg.nonneg _)))
    have hab : |f x| ≤ 2 * |f x - a| := by
      linarith only [hl, small, abs_sub_abs_le_abs_sub (f x) a]
    have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [mul_pow, sq_abs, sq_abs, show (2:ℝ)^2 = 4 by norm_num] at h
  have h := two_integral_bound (block.reg.int_sq a) block.reg.int (fun _ => sq_nonneg _) point
  linarith only [h, ha]

private lemma small_of_both {T : ℝ} (hρ : 0 < ρ)
    (hp : ρ * (1 * a - b)^2 ≤ T)
    (hn : ρ * (-1 * a - b)^2 ≤ T) (hT : 16 * T ≤ ρ) :
    |a| ≤ 1/4 ∧ |b| ≤ 1/4 := by
  have h : a^2 + b^2 ≤ (1/4)^2 := by
    apply le_of_mul_le_mul_left _ hρ
    linarith only [hp, hn, hT]
  have hh {x : ℝ} (hx : x^2 ≤ (1/4)^2) : |x| ≤ 1/4 :=
    (sq_le_sq.mp hx).trans (le_of_eq (abs_of_pos (by norm_num)))
  exact ⟨hh ((le_add_of_nonneg_right (sq_nonneg b)).trans h),
    hh ((le_add_of_nonneg_left (sq_nonneg a)).trans h)⟩

def HasPoincare (μ : Measure P) (slice : (P → ℝ) → (P → ℝ) → Prop) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ f e, Regular f e → slice f e →
    Concentrated μ f (K * ∫ x, e x ∂μ)

lemma block_poincare (hc : 0 < c) (h : HasPoincare μ slice) (C : ℝ) :
    HasPoincare (μ.prod μ) (GoodBlock μ slice C c) := by
  obtain ⟨K, hK, hp⟩ := h
  refine ⟨2 * c⁻¹ * μ.real univ * (4*K + K), by positivity, ?_⟩
  intro F E reg block
  obtain ⟨s, _, hs, safe⟩ := block.snd
  refine tensor reg hc hs hK ?_ ?_
  · exact block.fst.mono fun _ h =>
      hp _ _ (reg.comp (measurable_id'.prodMk measurable_const)) h
  · exact safe.mono fun _ h =>
      hp _ _ (reg.comp (measurable_const.prodMk measurable_id')) h

theorem signEstimate_of_hasPoincare (hC : 0 ≤ C) (hc : 0 < c) (h : HasPoincare μ slice) :
    SignEstimate μ slice C c := by
  obtain ⟨M', hM, hp⟩ := block_poincare hc h C
  let A := 4 * C * (M' + C)
  let B := 4 * M' + C
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let K := 1 + 16 * A + B
  have hAK : 16 * A ≤ K := by unfold K; linarith only [hB]
  have hBK : B ≤ K := by unfold K; linarith only [hA]
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro ρ hρ F E G D hf hg bpos bneg U hu hsmall
  let W := (∫ x, E x ∂μ.prod μ) + ∫ x, D x ∂μ.prod μ
  have hW : 0 ≤ W := add_nonneg (hf.reg.integral_nonneg _) (hg.reg.integral_nonneg _)
  have hT : 16 * (A * W) ≤ ρ := by
    rw [← mul_assoc]
    exact (mul_le_mul hAK hu hW (hB.trans hBK)).trans hsmall
  obtain ⟨x, hx⟩ := hp _ _ hf.reg hf
  obtain ⟨y, hy⟩ := hp _ _ hg.reg hg
  obtain ⟨sx, sy⟩ := small_of_both hρ
    (bpos.close (by norm_num) hf.reg hg.reg hC hρ hx hy)
    (bneg.close (by norm_num) hf.reg hg.reg hC hρ hx hy) hT
  refine (add_le_add (hf.bootstrap hC hx sx) (hg.bootstrap hC hy sy)).trans ?_
  rw [← mul_add]
  exact mul_le_mul hBK hu hW (hB.trans hBK)

/-! ## Gluing local Poincaré estimates -/

/-- Poincaré on a patch, allowing the full energy on the RHS. -/
def OnPatch (μ : Measure P) (slice : (P → ℝ) → (P → ℝ) → Prop) (s : Set P) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ f e, Regular f e → slice f e →
    Concentrated (μ.restrict s) f (K * ∫ x, e x ∂μ)

lemma OnPatch.union {s t : Set P}
    (hs : OnPatch μ slice s) (ht : OnPatch μ slice t)
    (pos : 0 < μ.real (s ∩ t)) :
    OnPatch μ slice (s ∪ t) := by
  obtain ⟨K, hK, hs⟩ := hs
  obtain ⟨L, hL, ht⟩ := ht
  let N := (μ.real (s ∩ t))⁻¹ * (2 * K + 2 * L)
  refine ⟨K + 2 * L + 2 * μ.real t * N, by unfold N; positivity, ?_⟩
  intro u E reg hu
  obtain ⟨x, hx⟩ := hs u E reg hu
  obtain ⟨y, hy⟩ := ht u E reg hu
  let W := ∫ z, E z ∂μ
  have close : (y-x)^2 ≤ N * W := by
    have h := two_integral_bound (a := 2) (b := 2) (μ := μ.restrict (s ∩ t))
      (reg.int_sq y) (reg.int_sq x) (fun _ => sq_nonneg (y-x))
      (.of_forall fun z => by rw [sub_sq_comm (u z) y]; exact tri ..)
    rw [setIntegral_const, smul_eq_mul] at h
    have left : (∫ z in s ∩ t, (u z-x)^2 ∂μ) ≤ K * W :=
      (setIntegral_mono_set (reg.int_sq _) (.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall inter_subset_left)).trans hx
    have right : (∫ z in s ∩ t, (u z-y)^2 ∂μ) ≤ L * W :=
      (setIntegral_mono_set (reg.int_sq _) (.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall inter_subset_right)).trans hy
    unfold N
    rw [mul_assoc, le_inv_mul_iff₀ pos]
    linarith only [h, left, right]
  refine ⟨x, ?_⟩
  refine (integral_mono_measure (Measure.restrict_union_le s t)
    (.of_forall fun _ => sq_nonneg _) ((reg.int_sq _).add_measure (reg.int_sq _))).trans ?_
  rw [integral_add_measure (reg.int_sq _) (reg.int_sq _)]
  have h := two_integral_bound (a := 2) (b := 2) (μ := μ.restrict t)
    (reg.int_sq y) (integrable_const ((y-x)^2)) (fun z => sq_nonneg (u z-x))
    (.of_forall fun _ => tri ..)
  rw [setIntegral_const, smul_eq_mul] at h
  unfold W at close
  linarith only [hx, hy, h,
    mul_le_mul_of_nonneg_left close (measureReal_nonneg (μ := μ) (s := t))]

/-- Overlapping patches can be combined (compare constants/apex values on
the overlap); thus patches containing some chosen point are directed and a cover. -/
theorem globalize [TopologicalSpace P] {T : Set P} (conn : IsConnected T)
    (compact : IsCompact T) (mass : ∀ᵐ x ∂μ, x ∈ T)
    (pos : ∀ s, IsOpen s → (s ∩ T).Nonempty → 0 < μ.real s)
    (patch : ∀ x ∈ T, ∃ s, IsOpen s ∧ x ∈ s ∧ OnPatch μ slice s) :
    HasPoincare μ slice := by
  obtain ⟨p, hp⟩ := conn.nonempty
  let I := {s : Set P // IsOpen s ∧ p ∈ s ∧ OnPatch μ slice s}
  have : Nonempty I := by
    obtain ⟨s, hs⟩ := patch p hp
    exact ⟨⟨s, hs⟩⟩
  have dir : Directed (· ⊆ ·) (fun i : I => i.1) := by
    rintro ⟨s, os, ps, hs⟩ ⟨t, ot, pt, ht⟩
    exact ⟨⟨s ∪ t, os.union ot, .inl ps,
      hs.union ht (pos _ (os.inter ot) ⟨p, ⟨ps, pt⟩, hp⟩)⟩,
      subset_union_left, subset_union_right⟩
  let R (x y : P) := ∃ s, IsOpen s ∧ x ∈ s ∧ y ∈ s ∧ OnPatch μ slice s
  have pair (x : P) (hx : x ∈ T) : R p x := by
    refine conn.isPreconnected.induction₂' R ?_ ?_ hp hx
    · intro y hy
      obtain ⟨s, os, ys, hs⟩ := patch y hy
      filter_upwards [mem_nhdsWithin_of_mem_nhds (os.mem_nhds ys)] with z zs
      exact ⟨⟨s, os, ys, zs, hs⟩, ⟨s, os, zs, ys, hs⟩⟩
    · rintro _ y _ _ hy _ ⟨s, os, xs, ys, hs⟩ ⟨t, ot, yt, zt, ht⟩
      exact ⟨s ∪ t, os.union ot, .inl xs, .inr zt,
        hs.union ht (pos _ (os.inter ot) ⟨y, ⟨ys, yt⟩, hy⟩)⟩
  have cover : T ⊆ ⋃ i : I, i.1 := by
    intro x hx
    obtain ⟨s, os, ps, xs, hs⟩ := pair x hx
    exact mem_iUnion.mpr ⟨⟨s, os, ps, hs⟩, xs⟩
  obtain ⟨⟨s, os, ps, hs⟩, sub⟩ :=
    compact.elim_directed_cover _ (fun i : I => i.2.1) cover dir
  have ae : ∀ᵐ x ∂μ, x ∈ s := mass.mono (fun _ h => sub h)
  rw [OnPatch, Measure.restrict_eq_self_of_ae_mem ae] at hs
  exact hs

end Yamabe.Localization.Propagation

end

end

end OAI
