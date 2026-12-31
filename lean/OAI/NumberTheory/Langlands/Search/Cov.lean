module

public import OAI.NumberTheory.Langlands.Search.GaussBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Covariance and elementary Gaussian bounds

Variables, covariance, exponential moments and tail bounds in a Gaussian space;
also numerical Mills bounds.
-/

/-! Single centered Gaussian variable without choosing a space. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

def Centered (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ v, μ.map X = gaussianReal 0 v

lemma GSpace.Var.centered {G : GSpace μ} (X : G.Var) :
    Centered μ X := ⟨X.measurable, _, X.law⟩

lemma second_of_gaussian (hX : Measurable X) {v} (h : μ.map X = gaussianReal 0 v) :
    (∫ ω, X ω * X ω ∂μ) = v := by
  calc
    _ = ∫ x, x * x ∂(μ.map X) :=
      (integral_map hX.aemeasurable (by fun_prop)).symm
    _ = _ := by
      rw [h]
      simpa only [variance_of_integral_eq_zero aemeasurable_id
        (show (∫ x, id x ∂(gaussianReal 0 v)) = 0 from integral_id_gaussianReal), id_eq, sq]
        using (variance_id_gaussianReal (μ := 0) (v := v))

namespace Centered

lemma meas (h : Centered μ X) : Measurable X := h.1

lemma prob (h : Centered μ X) : IsProbabilityMeasure μ := by
  obtain ⟨hm, v, hv⟩ := h
  have e := congrArg (fun ν : Measure ℝ => ν Set.univ) hv
  rw [Measure.map_apply hm MeasurableSet.univ, measure_univ] at e
  exact ⟨e⟩

lemma law (h : Centered μ X) :
    μ.map X = gaussianReal 0 (∫ ω, X ω * X ω ∂μ).toNNReal := by
  obtain ⟨hm, v, hv⟩ := h
  rw [second_of_gaussian hm hv, Real.toNNReal_coe]
  exact hv

lemma memLp (h : Centered μ X) : MemLp X 2 μ := by
  obtain ⟨hm, v, hv⟩ := h
  have h : MemLp id 2 (μ.map X) := by
    rw [hv]
    exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := v) 2
  exact h.comp_of_map hm.aemeasurable

lemma mgf_eq (h : Centered μ X) (t : ℝ) :
    mgf X μ t = Real.exp ((∫ ω, X ω * X ω ∂μ) * t ^ 2 / 2) := by
  obtain ⟨hm, v, hv⟩ := h
  rw [second_of_gaussian hm hv, mgf_gaussianReal ⟨hm.aemeasurable, hv⟩, zero_mul, zero_add]

lemma integral_exp (h : Centered μ X) :
    (∫ ω, Real.exp (X ω) ∂μ) = Real.exp ((∫ ω, X ω * X ω ∂μ) / 2) := by
  simpa only [mgf, one_mul, one_pow, mul_one] using h.mgf_eq 1

lemma integrable_exp_mul (h : Centered μ X) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ :=
  of_not_not fun hn => (Real.exp_pos _).ne' ((h.mgf_eq t).symm.trans (integral_undef hn))

lemma integral (h : Centered μ X) : (∫ ω, X ω ∂μ) = 0 := by
  have e := integral_map h.meas.aemeasurable (μ := μ) (f := fun x => x) (by fun_prop)
  rw [h.law, integral_id_gaussianReal] at e
  exact e.symm

end Centered

/-- Construct a Gaussian space from a submodule of centered Gaussians. -/
def GSpace.ofCentered (M : Submodule ℝ (Ω → ℝ)) (h : ∀ X ∈ M, Centered μ X) :
    GSpace μ where
  space := M
  measurable X hX := (h X hX).meas
  map_eq X hX := (h X hX).law

end OAI.NumberTheory.Langlands.Search

/-!
## Covariance and tails in a Gaussian space

Main convenience estimate: any event on which a built Gaussian variable is at least `a`
has probability at most `exp(variance/2 - a)`. Scaling is up to the caller.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}

namespace GSpace

lemma prob (G : GSpace μ) : IsProbabilityMeasure μ := (0 : G.Var).centered.prob

namespace Var

variable {G : GSpace μ} (X Y Z : G.Var)

lemma memLp : MemLp X 2 μ := X.centered.memLp

lemma integrable_mul : Integrable (fun ω => X ω * Y ω) μ :=
  X.memLp.integrable_mul Y.memLp

lemma cov_nonneg : 0 ≤ X.cov X :=
  integral_nonneg fun _ => mul_self_nonneg _

lemma cov_comm : X.cov Y = Y.cov X :=
  integral_congr_ae (.of_forall fun _ => mul_comm ..)

@[simp] lemma cov_zero_left : (0 : G.Var).cov X = 0 := by simp [cov]
@[simp] lemma cov_zero_right : X.cov 0 = 0 := by simp [cov]

lemma cov_add_left : (X + Y).cov Z = X.cov Z + Y.cov Z := by
  simp only [cov, add_apply, add_mul]
  exact integral_add (X.integrable_mul Z) (Y.integrable_mul Z)

lemma cov_add_right : X.cov (Y + Z) = X.cov Y + X.cov Z := by
  simp only [cov, add_apply, mul_add]
  exact integral_add (X.integrable_mul Y) (X.integrable_mul Z)

lemma cov_smul_left (r : ℝ) : (r • X).cov Y = r * X.cov Y := by
  simp only [cov, smul_apply, mul_assoc, integral_const_mul]

lemma cov_smul_right (r : ℝ) : X.cov (r • Y) = r * X.cov Y := by
  rw [cov_comm, cov_smul_left, cov_comm]

def covLeft (Y : G.Var) : G.Var →ₗ[ℝ] ℝ where
  toFun X := X.cov Y
  map_add' _ _ := cov_add_left ..
  map_smul' _ _ := cov_smul_left ..

def covRight (X : G.Var) : G.Var →ₗ[ℝ] ℝ where
  toFun Y := X.cov Y
  map_add' _ _ := cov_add_right ..
  map_smul' _ _ := cov_smul_right ..

@[simp] lemma cov_neg_left : (-X).cov Y = -X.cov Y := map_neg (covLeft Y) _
@[simp] lemma cov_neg_right : X.cov (-Y) = -X.cov Y := map_neg (covRight X) _

lemma cov_sub_left : (X - Y).cov Z = X.cov Z - Y.cov Z :=
  map_sub (covLeft Z) _ _

lemma cov_sub_right : X.cov (Y - Z) = X.cov Y - X.cov Z :=
  map_sub (covRight X) _ _

lemma cov_sum_left (s : Finset ι) (f : ι → G.Var) :
    (∑ i ∈ s, f i).cov Y = ∑ i ∈ s, (f i).cov Y :=
  map_sum (covLeft Y) f s

lemma cov_sum_right (s : Finset ι) (f : ι → G.Var) :
    X.cov (∑ i ∈ s, f i) = ∑ i ∈ s, X.cov (f i) :=
  map_sum (covRight X) f s

lemma cov_smul_self (r : ℝ) : (r • X).cov (r • X) = r ^ 2 * X.cov X := by
  rw [cov_smul_left, cov_smul_right, sq, mul_assoc]

open Filter

lemma ae_zero {X : G.Var} (h : X.cov X = 0) : ∀ᵐ ω ∂μ, X ω = 0 := by
  have eq := (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _)
    (X.integrable_mul X)).mp h
  exact eq.mono fun _ h' => mul_self_eq_zero.mp h'

lemma mgf_eq (t : ℝ) : mgf X μ t = Real.exp (X.cov X * t ^ 2 / 2) :=
  X.centered.mgf_eq t

lemma integral_exp : (∫ ω, Real.exp (X ω) ∂μ) = Real.exp (X.cov X / 2) :=
  X.centered.integral_exp

lemma integrable_exp : Integrable (fun ω => Real.exp (X ω)) μ :=
  of_not_not fun h => (Real.exp_pos _).ne' (X.integral_exp.symm.trans (integral_undef h))

/-- Exponential tail bound. -/
lemma prob_le (s : Set Ω) (a : ℝ) (h : ∀ ω ∈ s, a ≤ X ω) :
    μ.real s ≤ Real.exp (X.cov X / 2 - a) := by
  have := G.prob
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), ← X.integral_exp]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => (Real.exp_pos _).le) X.integrable_exp (Real.exp a))
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun ω hω => Real.exp_le_exp.mpr (h ω hω)) (Real.exp_pos _).le

lemma prob_le_scaled (s : Set Ω) (a : ℝ) (h : ∀ ω ∈ s, a ≤ X ω)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real s ≤ Real.exp (t ^ 2 * X.cov X / 2 - t * a) := by
  rw [← cov_smul_self]
  exact (t • X).prob_le _ _ fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) ht

lemma tail_le {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (h : X.cov X ≤ v) :
    μ.real {ω | a ≤ X ω} ≤ Real.exp (-(a ^ 2) / (2 * v)) := by
  refine (X.prob_le_scaled _ a (fun _ h => h) (a / v)
    (div_nonneg ha hv.le)).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (a / v) ^ 2 * v / 2 - a / v * a := sub_le_sub
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
        (by norm_num)) le_rfl
    _ = _ := by field_simp; ring

end Var
end GSpace

namespace Joint

variable {X : ι → Ω → ℝ} (h : Joint μ X)

def gSpace : GSpace μ := h.choose

def var (i : ι) : h.gSpace.Var := ⟨X i, h.choose_spec i⟩

@[simp] lemma var_apply (i : ι) (ω) : h.var i ω = X i ω := rfl

include h in
lemma prob : IsProbabilityMeasure μ := h.gSpace.prob

lemma comp {κ : Type*} (h : Joint μ X) (s : κ → ι) : Joint μ (fun i => X (s i)) :=
  ⟨h.gSpace, fun i => (h.var (s i)).mem⟩

lemma of_vars {G : GSpace μ} (Y : ι → G.Var) : Joint μ (fun i ω => Y i ω) :=
  ⟨G, fun i => (Y i).mem⟩

end Joint
end OAI.NumberTheory.Langlands.Search

end
end

/-! Elementary Mills bounds used in scan and spike estimates. -/

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

local notation "φ" => gaussianPDFReal 0 1

public lemma normal_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul _).congr_deriv
    (by dsimp; ring)

public lemma normal_tendsto : Tendsto φ atTop (𝓝 0) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_div]
  have h : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num))
  simpa only [mul_zero] using h.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma mills {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Ici t) ≤ φ t / t ∧
    φ t / t ≤ (1 + 1 / t ^ 2) * (gaussianReal 0 1).real (Ici t) := by
  let f (x : ℝ) := -(φ x / x)
  let g (x : ℝ) := (1 + 1 / x ^ 2) * φ x
  have lim : Tendsto f atTop (𝓝 0) := by
    simpa only [f, neg_zero, id_eq] using (normal_tendsto.div_atTop tendsto_id).neg
  have der : ∀ x ∈ Ici t, HasDerivAt f (g x) x := by
    intro x hx
    have hx' := ht.trans_le hx
    refine ((normal_deriv x).div (hasDerivAt_id' x) hx'.ne').neg.congr_deriv ?_
    dsimp [g]
    field_simp
    ring
  have gn : ∀ x ∈ Ioi t, 0 ≤ g x :=
    fun _ _ => mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
  have ig := integrableOn_Ioi_deriv_of_nonneg' der gn lim
  have eq : (∫ x in Ioi t, g x) = φ t / t := by
    simpa only [f, zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' der gn lim
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    integral_Ici_eq_integral_Ioi, ← eq, ← integral_const_mul]
  constructor
  · exact setIntegral_mono_on (integrable_gaussianPDFReal ..).integrableOn ig
      measurableSet_Ioi fun _ _ => le_mul_of_one_le_left (gaussianPDFReal_nonneg ..)
        (le_add_of_nonneg_right (by positivity))
  · refine setIntegral_mono_on ig
      ((integrable_gaussianPDFReal ..).const_mul _).integrableOn measurableSet_Ioi ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (one_div_le_one_div_of_le
      (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le (le_of_lt hx) _)))
      (gaussianPDFReal_nonneg ..)

public lemma mills_upper {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Ici t) ≤ φ t / t := (mills ht).1

public lemma mills_lower {t : ℝ} (ht : 0 < t) :
    (1 - 1 / t ^ 2) * (φ t / t) ≤ (gaussianReal 0 1).real (Ici t) := by
  obtain ⟨u, v⟩ := mills ht
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  refine v.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left u (by positivity))

end OAI.NumberTheory.Langlands.Search
