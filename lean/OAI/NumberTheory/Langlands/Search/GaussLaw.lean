module

public import OAI.NumberTheory.Langlands.Search.Cov
public import Mathlib.MeasureTheory.Measure.Tilted
import OAI.NumberTheory.Langlands.Search.Criterion
import Mathlib.Probability.Independence.Integration

/-!
# Finite Gaussian vectors

Matching laws by covariance, exponential tilting, independence and construction of
independent coordinates.
-/

/-! Matching laws of finite centered Gaussian vectors. -/

public section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

lemma prob_map {f : Ω → Ω'} (μ : Measure Ω) (hf : Measurable f)
    {s : Set Ω'} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs]
  rfl

namespace GSpace

open Var

variable {G : GSpace μ} {G' : GSpace ν}

lemma law_ext [Finite ι] (X : ι → G.Var) (Y : ι → G'.Var)
    (h : ∀ i j, (X i).cov (X j) = (Y i).cov (Y j)) :
    μ.map (fun ω i => X i ω) = ν.map (fun ω i => Y i ω) := by
  let := Fintype.ofFinite ι
  have := G.prob
  have := G'.prob
  refine map_eq_of_laplace (fun i => (X i).measurable)
    (fun i => (Y i).measurable) (fun c => ?_) (fun c => ?_)
  · simpa only [Var.sum_apply, Var.smul_apply] using
      (∑ i, c i • X i).integrable_exp
  · have ex := (∑ i, c i • X i).integral_exp
    have ey := (∑ i, c i • Y i).integral_exp
    simp only [Var.sum_apply, Var.smul_apply] at ex ey
    rw [ex, ey]
    -- Fixed order: expand left factors first.
    simp only [cov_sum_left, cov_smul_left]
    simp only [cov_sum_right, cov_smul_right, h]

lemma prob_eq [Finite ι] (X : ι → G.Var) (Y : ι → G'.Var)
    (h : ∀ i j, (X i).cov (X j) = (Y i).cov (Y j))
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    μ.real ((fun ω i => X i ω) ⁻¹' s) = ν.real ((fun ω i => Y i ω) ⁻¹' s) := by
  rw [← prob_map μ (measurable_pi_iff.mpr fun i => (X i).measurable) hs,
    law_ext X Y h]
  exact prob_map _ (measurable_pi_iff.mpr fun i => (Y i).measurable) hs

lemma joint_map [Finite ι] (X : ι → G.Var) :
    Joint (μ.map (fun ω i => X i ω)) (fun i x => x i) := by
  let := Fintype.ofFinite ι
  apply Joint.of_sums
  intro c
  obtain ⟨-, v, hv⟩ := (∑ i, c i • X i).centered
  have hm : Measurable (fun x : ι → ℝ => ∑ i, c i * x i) := by fun_prop
  refine ⟨hm, v, ?_⟩
  rw [Measure.map_map hm (measurable_pi_iff.mpr fun i => (X i).measurable), ← hv]
  apply congrArg (fun f => μ.map f)
  funext
  simp

lemma cov_map (X : ι → G.Var) (i j : ι) :
    (∫ x, x i * x j ∂(μ.map (fun ω i => X i ω))) = (X i).cov (X j) :=
  integral_map (measurable_pi_iff.mpr (fun i => (X i).measurable)).aemeasurable (by fun_prop)

end GSpace
end OAI.NumberTheory.Langlands.Search

/-! Exponential tilting and shift of centered Gaussian observations. -/

namespace OAI.NumberTheory.Langlands.Search.GSpace.Var
open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
  (Z : G.Var)

lemma tilted_prob : IsProbabilityMeasure (μ.tilted Z) := by
  have := G.prob
  exact isProbabilityMeasure_tilted Z.integrable_exp

lemma tilted_real (s : Set Ω) :
    (μ.tilted Z).real s = ∫ ω in s, Real.exp (Z ω - Z.cov Z / 2) ∂μ := by
  have := G.prob
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, Z.integral_exp]
  simp only [← Real.exp_sub]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)

private lemma integrable_density :
    Integrable (fun ω => Real.exp (Z ω - Z.cov Z / 2)) μ := by
  simp only [Real.exp_sub]
  exact Z.integrable_exp.div_const _

open Filter in
lemma le_tilted {s : Set Ω} (hs : MeasurableSet s) (a : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ s → a ≤ Z ω - Z.cov Z / 2) :
    μ.real s * Real.exp a ≤ (μ.tilted Z).real s := by
  have := G.prob
  rw [Z.tilted_real, ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae (integrable_const _) Z.integrable_density.integrableOn
  exact (ae_restrict_iff' hs).mpr (h.mono fun _ hω hs => Real.exp_le_exp.mpr (hω hs))

lemma tilted_le {s : Set Ω} (hs : MeasurableSet s) (a : ℝ)
    (h : ∀ ω ∈ s, Z ω - Z.cov Z / 2 ≤ a) :
    (μ.tilted Z).real s ≤ μ.real s * Real.exp a := by
  have := G.prob
  rw [Z.tilted_real, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on Z.integrable_density.integrableOn
    (integrable_const _) hs fun ω hs => Real.exp_le_exp.mpr (h ω hs)

lemma tilted_exp (X : G.Var) :
    (∫ ω, Real.exp (X ω) ∂(μ.tilted Z)) =
      Real.exp (X.cov X / 2 + Z.cov X) := by
  rw [integral_exp_tilted, Z.integral_exp]
  change (∫ ω, Real.exp ((Z + X) ω) ∂μ) / _ = _
  rw [integral_exp, ← Real.exp_sub]
  congr 1
  rw [cov_add_left, cov_add_right, cov_add_right, cov_comm X Z]
  ring

lemma tilted_map [Finite ι] (X : ι → G.Var) :
    (μ.tilted Z).map (fun ω i => X i ω) =
      μ.map (fun ω i => X i ω + Z.cov (X i)) := by
  let := Fintype.ofFinite ι
  have := G.prob
  refine map_eq_of_laplace (fun i => (X i).measurable)
    (fun i => (X i).measurable.add measurable_const) (fun c => ?_) (fun c => ?_)
  · have h := Z.tilted_exp (∑ i, c i • X i)
    simp only [sum_apply, Var.smul_apply] at h
    exact of_not_not fun hn => (Real.exp_pos _).ne' (h.symm.trans (integral_undef hn))
  · simp only [mul_add, Finset.sum_add_distrib, Real.exp_add, integral_mul_const]
    have h := Z.tilted_exp (∑ i, c i • X i)
    rw [Real.exp_add, ← integral_exp] at h
    simpa only [sum_apply, Var.smul_apply, cov_sum_right, cov_smul_right] using h

lemma tilted_event [Finite ι] (X : ι → G.Var)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (μ.tilted Z).real {ω | (fun i => X i ω) ∈ s} =
      μ.real {ω | (fun i => X i ω + Z.cov (X i)) ∈ s} := by
  exact (prob_map _ (measurable_pi_iff.mpr fun i => (X i).measurable) hs).symm.trans
    (by rw [tilted_map]; exact prob_map _ (by fun_prop) hs)

end OAI.NumberTheory.Langlands.Search.GSpace.Var

end

/-! Event independence for orthogonal blocks of a Gaussian space. -/

namespace OAI.NumberTheory.Langlands.Search.GSpace
open Var
open MeasureTheory

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}

private lemma exp_split (X Y : G.Var) (h : X.cov Y = 0) :
    (∫ ω, Real.exp (X ω + Y ω) ∂μ) =
      ∫ z, Real.exp (X z.1 + Y z.2) ∂(μ.prod μ) := by
  have := G.prob
  change (∫ ω, Real.exp ((X + Y) ω) ∂μ) = _
  rw [Var.integral_exp, cov_add_left, cov_add_right, cov_add_right,
    cov_comm Y X, h, add_zero, zero_add, add_div]
  simp_rw [Real.exp_add]
  exact (congrArg₂ _ X.integral_exp.symm Y.integral_exp.symm).trans
    (integral_prod_mul (fun ω => Real.exp (X ω)) (fun ω => Real.exp (Y ω))).symm

public lemma orthogonal [Finite ι] [Finite κ] (X : ι → G.Var) (Y : κ → G.Var)
    (h : ∀ i j, (X i).cov (Y j) = 0)
    {s : Set (ι → ℝ)} {t : Set (κ → ℝ)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real {ω | (fun i => X i ω) ∈ s ∧ (fun j => Y j ω) ∈ t} =
      μ.real {ω | (fun i => X i ω) ∈ s} * μ.real {ω | (fun j => Y j ω) ∈ t} := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have := G.prob
  let Z : ι ⊕ κ → G.Var := Sum.elim X Y
  let W : ι ⊕ κ → Ω × Ω → ℝ :=
    Sum.elim (fun i z => X i z.1) (fun j z => Y j z.2)
  have mw (i) : Measurable (W i) := by
    cases i
    · exact (X _).measurable.comp measurable_fst
    · exact (Y _).measurable.comp measurable_snd
  have eq : μ.map (fun ω i => Z i ω) = (μ.prod μ).map (fun z i => W i z) := by
    refine map_eq_of_laplace (fun i => (Z i).measurable) mw (fun c => ?_) (fun c => ?_)
    · simpa only [Var.sum_apply, Var.smul_apply] using
        (∑ i, c i • Z i).integrable_exp
    · have e := exp_split (∑ i, c (.inl i) • X i) (∑ j, c (.inr j) • Y j) (by
        simp only [cov_sum_left, cov_smul_left]
        simp [cov_sum_right, cov_smul_right, h])
      simpa only [Var.sum_apply, Var.smul_apply, Fintype.sum_sum_type,
        Z, W, Sum.elim_inl, Sum.elim_inr] using e
  let u : Set (ι ⊕ κ → ℝ) :=
    (fun z i => z (.inl i)) ⁻¹' s ∩ (fun z j => z (.inr j)) ⁻¹' t
  have hu : MeasurableSet u :=
    (hs.preimage (by fun_prop)).inter (ht.preimage (by fun_prop))
  have e := congrArg (fun m => m.real u) eq
  rw [prob_map _ (measurable_pi_iff.mpr fun i => (Z i).measurable) hu,
    prob_map _ (measurable_pi_iff.mpr mw) hu] at e
  refine e.trans ?_
  change (μ.prod μ).real ({ω | (fun i => X i ω) ∈ s} ×ˢ {ω | (fun j => Y j ω) ∈ t}) = _
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

public lemma orthogonal_prod [Finite κ] [Fintype ι] (X : ι → κ → G.Var)
    (h : ∀ i j, i ≠ j → ∀ k l, (X i k).cov (X j l) = 0)
    {s : ι → Set (κ → ℝ)} (hs : ∀ i, MeasurableSet (s i)) :
    μ.real {ω | ∀ i, (fun k => X i k ω) ∈ s i} =
      ∏ i, μ.real {ω | (fun k => X i k ω) ∈ s i} := by
  classical
  have := G.prob
  suffices ∀ t : Finset ι, μ.real {ω | ∀ i ∈ t, (fun k => X i k ω) ∈ s i} =
      ∏ i ∈ t, μ.real {ω | (fun k => X i k ω) ∈ s i} by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    let u : Set (t × κ → ℝ) := {z | ∀ j : t, (fun k => z (j, k)) ∈ s j}
    have hu : MeasurableSet u := by
      rw [show u = ⋂ j : t, (fun z k => z (j, k)) ⁻¹' s j by
        ext
        simp only [u, Set.mem_iInter]
        rfl]
      exact .iInter fun j => (hs j).preimage (by fun_prop)
    have e := orthogonal (X i) (fun p : t × κ => X p.1 p.2)
      (fun k p => h i p.1 (fun he => hi (he.symm ▸ p.1.property)) k p.2) (hs i) hu
    rw [Finset.prod_insert hi, ← ih]
    simpa [u] using e

end OAI.NumberTheory.Langlands.Search.GSpace

/-! Finite independent centered Gaussian coordinates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {ι : Type*}

namespace GSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}

/-- Variables with diagonal covariance given by `v`. -/
structure Diagonal (X : ι → G.Var) (v : ι → ℝ) : Prop where
  self (i) : (X i).cov (X i) = v i
  off {i j} : i ≠ j → (X i).cov (X j) = 0

variable {X : ι → G.Var} {v : ι → ℝ}

lemma Diagonal.cov_sum [Fintype ι] (h : Diagonal X v) (c : ι → ℝ) (i : ι) :
    (X i).cov (∑ j, c j • X j) = c i * v i := by
  rw [Var.cov_sum_right, Finset.sum_eq_single i]
  · rw [Var.cov_smul_right, h.self]
  · intro j _ hj
    rw [Var.cov_smul_right, h.off (Ne.symm hj), mul_zero]
  · simp

lemma Diagonal.cov_sums [Fintype ι] (h : Diagonal X v) (c d : ι → ℝ) :
    (∑ i, c i • X i).cov (∑ i, d i • X i) = ∑ i, c i * d i * v i := by
  simp only [Var.cov_sum_left, Var.cov_smul_left, h.cov_sum, mul_assoc]

lemma Diagonal.cov_partial (h : Diagonal X v) (s : Finset ι) (i : ι)
    [DecidableEq ι] :
    (X i).cov (∑ j ∈ s, X j) = if i ∈ s then v i else 0 := by
  rw [Var.cov_sum_right]
  split
  next hi =>
    exact (Finset.sum_eq_single_of_mem i hi (fun _ _ h' => h.off (Ne.symm h'))).trans (h.self i)
  next hi =>
    exact Finset.sum_eq_zero fun _ hj => h.off fun e => hi (e.symm ▸ hj)

lemma Diagonal.cov_partials (h : Diagonal X v) [DecidableEq ι] (s t : Finset ι) :
    (∑ i ∈ s, X i).cov (∑ j ∈ t, X j) = ∑ i ∈ s ∩ t, v i := by
  rw [Var.cov_sum_left]
  simp_rw [h.cov_partial, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

end GSpace

lemma exists_white [Finite ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ (μ : Measure (ι → ℝ)) (G : GSpace μ) (X : ι → G.Var), GSpace.Diagonal X v := by
  let := Fintype.ofFinite ι
  let p (i : ι) := gaussianReal 0 (v i).toNNReal
  let μ := Measure.pi p
  let X (i : ι) (x : ι → ℝ) := x i
  have h : Joint μ X := by
    apply Joint.of_sums
    intro c
    have m : Measurable (fun x => ∑ i, c i * X i x) := by unfold X; fun_prop
    have vn : 0 ≤ ∑ i, v i * c i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)
    refine ⟨m, ⟨_, vn⟩, map_gaussian_of_mgf m _ (fun t => ?_)⟩
    calc
      _ = ∫ x, ∏ i, Real.exp (t * c i * x i) ∂μ := by
        simp only [mgf, Finset.mul_sum, Real.exp_sum, X, mul_assoc]
      _ = ∏ i, ∫ x, Real.exp (t * c i * x) ∂(p i) :=
        integral_fintype_prod_eq_prod (fun i x => Real.exp (t * c i * x))
      _ = ∏ i, Real.exp (v i * c i ^ 2 * t ^ 2 / 2) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        change mgf id (gaussianReal 0 _) _ = _
        rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (hv i)]
        apply congrArg Real.exp
        ring
      _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul]; rfl
  have mx (i) : Measurable (X i) := measurable_pi_apply i
  refine ⟨μ, h.gSpace, h.var, ⟨?_, ?_⟩⟩
  · intro i
    exact (second_of_gaussian (mx i) (measurePreserving_eval p i).map_eq).trans
      (Real.coe_toNNReal _ (hv i))
  · intro i j hij
    have e : iIndepFun X μ := iIndepFun_pi (μ := p) (X := fun _ => id)
      (fun _ => aemeasurable_id)
    have hz : (∫ x, X i x ∂μ) = 0 := (h.var i).centered.integral
    calc
      _ = (∫ x, X i x ∂μ) * ∫ x, X j x ∂μ :=
        (e.indepFun hij).integral_fun_mul_eq_mul_integral
          (mx i).aestronglyMeasurable (mx j).aestronglyMeasurable
      _ = _ := by rw [hz, zero_mul]

end OAI.NumberTheory.Langlands.Search
