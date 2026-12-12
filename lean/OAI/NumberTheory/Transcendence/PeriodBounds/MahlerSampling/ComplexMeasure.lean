module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
import all OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly.Jensen
import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.Equidistribution
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum

-- Reuse Jensen's private UnitAddCircle average and integrability lemmas together,
-- including interval normalization (avoid duplicating ~25 lines).

/-!
# Complex Mahler measure

Here for ordinary polynomials, in any finite number of variables,
complex coefficients. We also need continuity on families of nonzero
polynomials. We use a line-slicing argument via univariate continuity
(proved below), and in particular give the integrability justification.

Reuse especially OAI.NumberTheory.PadicHodge (for Laurent polynomials), including
weight, torus, measure and Fubini techniques. This also adapts the proofs of `Sig`.

Key steps:

* Univariate continuity away from zero, in a compact family where
  evaluation is jointly continuous in parameter and argument
  (and degree bounded). On fixed bounded degree, the non-logarithmic
  measure has compact graph over its sublevel sets, by successively
  peeling off normalized linear factors.
* Slice along 1-dimensional toral cosets with variable speeds
  (nonnegative integer weights), with some coefficient detected
  uniquely by its weight (e.g. all weights distinct on support).
  The resulting univariate polynomial never vanishes *identically*,
  even though it can develop zeros on the circle, and its Mahler
  measure is continuous in the slice parameters.
* `slicing`: iterated integral formula along the slices including
  justification of integrability, using that the mean along slices
  is continuous and the log integrand is bounded above.
* Deduce lower bound via leading coefficient of the slice, and
  continuity on compact families as in univariate case. This last,
  `continuous_arch`, will be used in arithmetic sampling.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Real MeasureTheory Filter OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod
open scoped Topology

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.torusProb

public lemma integral_phase_eq_average (f : ℂ → ℝ) :
    (∫ t : UnitAddCircle, f t.toCircle) = circleAverage f 0 1 :=
  OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly.average f

private lemma exp_integral_log_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℂ} (hf : Integrable (fun t => log ‖f t‖) μ)
    (hn : ∀ᵐ t ∂μ, f t ≠ 0) {r : ℝ} (hr : ∀ t, ‖f t‖ ≤ r) :
    exp (∫ t, log ‖f t‖ ∂μ) ≤ r := by
  obtain ⟨t, ht⟩ := hn.exists
  rw [← le_log_iff_exp_le ((norm_pos_iff.mpr ht).trans_le (hr t))]
  have := integral_mono_ae hf (integrable_const (log r))
    (hn.mono fun _ h => log_le_log (norm_pos_iff.mpr h) (hr _))
  simpa using this

private def ph (t : UnitAddCircle) : ℂ := t.toCircle

section OneVariable
open Polynomial

private lemma one_int (p : ℂ[X]) :
    Integrable (fun t => log ‖p.eval (ph t)‖) :=
  OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly.integrable (f := fun z => log ‖p.eval z‖) p.continuous.norm.measurable.log
    (intervalIntegrable_mahlerMeasure p)

private lemma one_eq (p : ℂ[X]) :
    p.logMahlerMeasure = ∫ t, log ‖p.eval (ph t)‖ :=
  (integral_phase_eq_average (fun z => log ‖p.eval z‖)).symm

private lemma one_ae {p : ℂ[X]} (hp : p ≠ 0) : ∀ᵐ t, p.eval (ph t) ≠ 0 := by
  have := OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly.torusNull
  have hinj : Function.Injective ph :=
    Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  simp only [ae_iff, not_not]
  exact ((finite_setOfPred_isRoot hp).preimage hinj.injOn).measure_zero _

private lemma exp_one {p : ℂ[X]} (h : p ≠ 0) : exp p.logMahlerMeasure = p.mahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, exp_log (mahlerMeasure_pos_of_ne_zero h)]

/- For continuity in bounded degree we use compactness of the graph
over a bounded-Mahler-measure set. We peel off one linear factor
with Mahler measure 1. -/

private def lin (x : ℂ × ℂ) : ℂ[X] := C x.1 * X + C x.2

private lemma lin_m (x : ℂ × ℂ) : (lin x).mahlerMeasure = ‖x‖ := by
  rw [Prod.norm_def, lin]
  by_cases h : x.1 = 0
  · simp [h]
  exact mahlerMeasure_C_mul_X_add_C h _

private lemma peel {n : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ n + 1) :
    ∃ x : ℂ × ℂ, ‖x‖ = 1 ∧ ∃ q : ℂ[X], q.natDegree ≤ n ∧ p = q * lin x := by
  by_cases hp : p.natDegree ≤ n
  · exact ⟨(0, 1), by simp [Prod.norm_def], p, hp, by simp [lin]⟩
  have hpos : 0 < p.natDegree := by omega
  obtain ⟨a, ha⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hpos)
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ha
  have hq : q ≠ 0 := by rintro rfl; simp at hpos
  rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at h
  let x := ((1 : ℂ), -a)
  let c := (‖x‖ : ℂ)
  have hx : ‖x‖ ≠ 0 := by simp [x]; positivity
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  refine ⟨c⁻¹ • x, ?_, C c * q, (natDegree_C_mul_le _ _).trans (by omega), ?_⟩
  · rw [norm_smul, norm_inv]
    simp only [c, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx]
  dsimp [lin, x]
  simp only [mul_one, map_mul, map_neg]
  rw [mul_comm _ q, mul_comm _ q, mul_assoc, ← mul_add, ← mul_assoc (C c), ← map_mul,
    mul_inv_cancel₀ hc, map_one, one_mul, ← sub_eq_add_neg]

private def body (n : ℕ) (B : ℝ) : Set ((ℂ → ℂ) × ℝ) :=
  { x | ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.mahlerMeasure ≤ B ∧
    ((fun z => p.eval z), p.mahlerMeasure) = x }

private lemma compact_body (n : ℕ) (B : ℝ) : IsCompact (body n B) := by
  induction n with
  | zero =>
    let f (a : ℂ) : (ℂ → ℂ) × ℝ := ((fun _ => a), ‖a‖)
    have : body 0 B = f '' Metric.closedBall 0 B := by
      ext x
      constructor
      · rintro ⟨p, h, hB, rfl⟩
        obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)⟩
        exact ⟨a, by simpa using hB, by simp [f]⟩
      · rintro ⟨a, h, rfl⟩
        exact ⟨C a, by simp, by simpa using h, by simp [f]⟩
    rw [this]
    exact (isCompact_closedBall _ _).image (by unfold f; fun_prop)
  | succ n ih =>
    let f (x : ((ℂ → ℂ) × ℝ) × ℂ × ℂ) :=
      ((fun z => x.1.1 z * (x.2.1 * z + x.2.2)), x.1.2)
    have : body (n + 1) B = f '' (body n B ×ˢ Metric.sphere 0 1) := by
      ext y
      constructor
      · rintro ⟨p, h, hB, rfl⟩
        obtain ⟨x, hx, q, hq, rfl⟩ := peel h
        rw [mahlerMeasure_mul, lin_m, hx, mul_one] at hB ⊢
        exact ⟨(_, x), ⟨⟨q, hq, hB, rfl⟩, by simpa⟩, by simp [f, lin]⟩
      · rintro ⟨⟨_, x⟩, ⟨⟨q, hq, hB, rfl⟩, hx⟩, rfl⟩
        have hx' : ‖x‖ = 1 := by simpa using hx
        refine ⟨q * lin x, natDegree_mul_le.trans (add_le_add hq ?_), ?_, ?_⟩
        · unfold lin
          compute_degree!
        · simpa only [mahlerMeasure_mul, lin_m, hx', mul_one]
        · rw [mahlerMeasure_mul, lin_m, hx', mul_one]
          simp [f, lin]
    rw [this]
    refine (ih.prod (isCompact_sphere ..)).image ?_
    unfold f
    fun_prop

private lemma one_cont {T : Type} [TopologicalSpace T] [CompactSpace T]
    (p : T → ℂ[X]) (hn : ∀ t, p t ≠ 0) (n : ℕ) (hd : ∀ t, (p t).natDegree ≤ n)
    (hc : Continuous fun x : T × ℂ => (p x.1).eval x.2) :
    Continuous (fun t => (p t).logMahlerMeasure) := by
  let v (x : T × UnitAddCircle) := (p x.1).eval (ph x.2)
  have hv : Continuous v :=
    hc.comp (continuous_fst.prodMk ((by unfold ph; fun_prop : Continuous ph).comp continuous_snd))
  obtain ⟨B, hB⟩ := (isCompact_range hv.norm).bddAbove
  have hb (t : T) : (p t).mahlerMeasure ≤ B := by
    rw [← exp_one (hn t), one_eq]
    exact exp_integral_log_le (one_int _) (one_ae (hn t)) fun x => hB ⟨(t, x), rfl⟩
  have he : Continuous (fun t z => (p t).eval z) :=
    continuous_pi (fun _ => hc.comp (continuous_id.prodMk continuous_const))
  simp_rw [logMahlerMeasure_eq_log_MahlerMeasure]
  refine Continuous.log ?_ (fun t => (mahlerMeasure_pos_of_ne_zero (hn t)).ne')
  rw [continuous_iff_isClosed]
  intro s hs
  have hi := ((compact_body n B).inter_right (hs.preimage continuous_snd)).image continuous_fst
  convert hi.isClosed.preimage he using 1
  ext t
  constructor
  · exact fun h => ⟨_, ⟨⟨p t, hd t, hb t, rfl⟩, h⟩, rfl⟩
  · rintro ⟨_, ⟨⟨q, -, -, rfl⟩, h⟩, e⟩
    have : q = p t := Polynomial.funext (congrFun e)
    subst q
    exact h

end OneVariable

open MvPolynomial

variable {ι κ : Type}

private lemma arch_val [Fintype ι] (P : MvPolynomial ι ℂ) :
    arch P = ∫ θ, log ‖eval (phase θ) P‖ := by
  unfold arch
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

/- For weights v on variables, slice along t ↦ θᵢ + vᵢ • t.
The needed nonvanishing follows if some coefficient is detected
by its weight alone. -/

private def slice (v : ι → ℕ) (P : MvPolynomial ι ℂ) (θ : ι → UnitAddCircle) : Polynomial ℂ :=
  ∑ d ∈ P.support, Polynomial.monomial (Finsupp.weight v d)
    (P.coeff d * ∏ i ∈ d.support, phase θ i ^ d i)

private lemma eval_slice (v : ι → ℕ) (P : MvPolynomial ι ℂ) (θ : ι → UnitAddCircle) (z : ℂ) :
    (slice v P θ).eval z = eval (fun i => phase θ i * z ^ v i) P := by
  simp only [slice, Polynomial.eval_finsetSum, Polynomial.eval_monomial, eval_eq,
    mul_pow, Finset.prod_mul_distrib, ← pow_mul', Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_assoc]

private def Detected (v : ι → ℕ) (P : MvPolynomial ι ℂ) (d : ι →₀ ℕ) : Prop :=
  d ∈ P.support ∧ ∀ e ∈ P.support, e ≠ d → Finsupp.weight v e ≠ Finsupp.weight v d

private lemma detected_coeff {v : ι → ℕ} {P : MvPolynomial ι ℂ}
    {d : ι →₀ ℕ} (h : Detected v P d) (θ : ι → UnitAddCircle) :
    ‖(slice v P θ).coeff (Finsupp.weight v d)‖ = ‖P.coeff d‖ := by
  rw [slice, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem d h.1]
  · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
    simp [norm_prod, phase]
  · intro e he hne
    rw [Polynomial.coeff_monomial, ite_eq_right (h.2 e he hne)]

private lemma detected_nonzero {v : ι → ℕ} {P : MvPolynomial ι ℂ}
    {d : ι →₀ ℕ} (h : Detected v P d) (θ : ι → UnitAddCircle) :
    (slice v P θ).coeff (Finsupp.weight v d) ≠ 0 := by
  rw [← norm_ne_zero_iff, detected_coeff h]
  exact norm_ne_zero_iff.mpr (mem_support_iff.mp h.1)

private lemma slice_ne {v : ι → ℕ} {P : MvPolynomial ι ℂ}
    (h : ∃ d, Detected v P d) (θ : ι → UnitAddCircle) : slice v P θ ≠ 0 := by
  obtain ⟨d, hd⟩ := h
  intro e
  exact detected_nonzero hd θ (by rw [e, Polynomial.coeff_zero])

private lemma slice_deg {v : ι → ℕ} {P : MvPolynomial ι ℂ}
    (θ : ι → UnitAddCircle) {n : ℕ} (h : ∀ d ∈ P.support, Finsupp.weight v d ≤ n) :
    (slice v P θ).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
    (Polynomial.natDegree_monomial_le _).trans (h d hd)

private lemma cont_slice {T : Type} [TopologicalSpace T] [CompactSpace T]
    (v : ι → ℕ) (s : Finset (ι →₀ ℕ)) (P : T → MvPolynomial ι ℂ)
    (hc : Continuous (fun x : T × (ι → ℂ) => eval x.2 (P x.1)))
    (hs : ∀ t, (P t).support ⊆ s)
    (hv : ∀ t, ∃ d, Detected v (P t) d) (θ : T → ι → UnitAddCircle)
    (hθ : Continuous θ) :
    Continuous (fun t => (slice v (P t) (θ t)).logMahlerMeasure) := by
  refine one_cont _ (fun t => slice_ne (hv t) _) (s.sup (Finsupp.weight v)) (fun t => ?_) ?_
  · exact slice_deg _ (fun d hd => Finset.le_sup (f := Finsupp.weight v) (hs t hd))
  · simp_rw [eval_slice]
    refine hc.comp (continuous_fst.prodMk (continuous_pi (fun i => ?_)))
    unfold phase
    fun_prop

private def slide (v : ι → ℕ) (x : (ι → UnitAddCircle) × UnitAddCircle) (i : ι) :=
  x.1 i + v i • x.2

private lemma slide_mp [Fintype ι] (v : ι → ℕ) : MeasurePreserving (slide v) := by
  let g (t : UnitAddCircle) (θ : ι → UnitAddCircle) := θ + fun i => v i • t
  have hm : Measurable (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
  have ha : ∀ᵐ t, Measure.map (g t) volume = volume :=
    .of_forall fun _ => (measurePreserving_add_right volume _).map_eq
  exact measurePreserving_snd.comp (((MeasurePreserving.id volume).skew_product hm ha).comp
    Measure.measurePreserving_swap)

private lemma eval_slide (v : ι → ℕ) (P : MvPolynomial ι ℂ) (θ) (t) :
    eval (phase (slide v (θ, t))) P = (slice v P θ).eval (ph t) := by
  rw [eval_slice]
  have : phase (slide v (θ, t)) = fun i => phase θ i * ph t ^ v i := by
    funext i
    simp [phase, slide, ph, AddCircle.toCircle_add, AddCircle.toCircle_nsmul]
  rw [this]

private lemma cont_eval (P : MvPolynomial ι ℂ) : Continuous (fun θ => eval (phase θ) P) :=
  P.continuous_eval.comp (by unfold phase; fun_prop)

private lemma cont_slice' {v : ι → ℕ} (P : MvPolynomial ι ℂ)
    (h : ∃ d, Detected v P d) :
    Continuous (fun θ => (slice v P θ).logMahlerMeasure) :=
  cont_slice v P.support (fun _ => P) (P.continuous_eval.comp continuous_snd)
    (fun _ => Finset.Subset.refl _) (fun _ => h) id continuous_id

-- Follows/adapts OAI.NumberTheory.PadicHodge.Mahler.malog_fiber; use direct continuity
-- of fiberwise means and subtract the log from a large constant.
private lemma slicing [Fintype ι] {v : ι → ℕ} (P : MvPolynomial ι ℂ)
    (h : ∃ d, Detected v P d) :
    (∀ᵐ θ, eval (phase θ) P ≠ 0) ∧
    Integrable (fun θ => log ‖eval (phase θ) P‖) ∧
    arch P = ∫ θ, (slice v P θ).logMahlerMeasure := by
  have mp : MeasurePreserving (slide v) (volume.prod volume) volume := slide_mp v
  constructor
  · have hm : MeasurableSet {θ | eval (phase θ) P ≠ 0} :=
      (cont_eval P).measurable (measurableSet_singleton 0).compl
    rw [← mp.map_eq, ae_map_iff mp.measurable.aemeasurable hm,
      Measure.ae_prod_iff_ae_ae (p := fun x => eval (phase (slide v x)) P ≠ 0)
        (hm.preimage mp.measurable)]
    simp_rw [eval_slide]
    exact .of_forall fun θ => one_ae (slice_ne h θ)
  let L (θ) := log ‖eval (phase θ) P‖
  have hm : Measurable L := (cont_eval P).norm.measurable.log
  have he (θ) : (∫ t, L (slide v (θ, t))) = (slice v P θ).logMahlerMeasure := by
    simp only [L, eval_slide, one_eq]
  obtain ⟨B, hB⟩ := (isCompact_range (cont_eval P).norm).bddAbove
  let f x := B - L (slide v x)
  have hf (x) : 0 ≤ f x := sub_nonneg.mpr ((log_le_self (norm_nonneg _)).trans (hB ⟨_, rfl⟩))
  have hθ (θ) : Integrable (fun t => L (slide v (θ, t))) := by
    simp_rw [L, eval_slide]
    exact one_int _
  have hi : Integrable (L ∘ slide v) (volume.prod volume) := by
    suffices hfi : Integrable f (volume.prod volume) by
      refine ((integrable_const B).sub hfi).congr (.of_forall fun x => sub_sub_cancel _ _)
    have : Measurable f := measurable_const.sub (hm.comp mp.measurable)
    rw [integrable_prod_iff this.aestronglyMeasurable]
    refine ⟨.of_forall fun θ => (integrable_const _).sub (hθ θ), ?_⟩
    simp_rw [Real.norm_of_nonneg (hf _), f, integral_sub (integrable_const _) (hθ _), he]
    exact OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.int_cont (continuous_const.sub (cont_slice' P h))
  refine ⟨(mp.integrable_comp hm.aestronglyMeasurable).mp hi, ?_⟩
  rw [arch_val]
  change (∫ θ, L θ) = _
  rw [← OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.int_mp (slide_mp v) hm.stronglyMeasurable, Measure.volume_eq_prod,
      integral_prod (fun x => L (slide v x)) hi]
  simp only [he]

private lemma lead_le [Fintype ι] {P : MvPolynomial ι ℂ} (d : ι →₀ ℕ) (v : ι → ℕ)
    (hv : ∀ e ∈ P.support, e ≠ d → Finsupp.weight v e < Finsupp.weight v d) :
    ‖P.coeff d‖ ≤ exp (arch P) := by
  by_cases hd : d ∈ P.support
  swap
  · simp [notMem_support_iff.mp hd, (exp_pos _).le]
  have h : Detected v P d := ⟨hd, fun _ he hne => (hv _ he hne).ne⟩
  rw [(slicing P ⟨_, h⟩).2.2, ← log_le_iff_le_exp (norm_pos_iff.mpr (mem_support_iff.mp hd))]
  have this (θ) : log ‖P.coeff d‖ ≤ (slice v P θ).logMahlerMeasure := by
    have he : (slice v P θ).natDegree = Finsupp.weight v d := by
      refine le_antisymm (slice_deg θ ?_)
        (Polynomial.le_natDegree_of_ne_zero (detected_nonzero h θ))
      intro e he
      by_cases heq : e = d
      · exact heq ▸ le_rfl
      · exact (hv _ he heq).le
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    apply log_le_log (norm_pos_iff.mpr (mem_support_iff.mp hd))
    rw [← detected_coeff h θ, ← he, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_le_mahlerMeasure _
  simpa using integral_mono (integrable_const _) (OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.int_cont (cont_slice' P ⟨_, h⟩)) this

private lemma has_weight [Finite ι] (s : Finset (ι →₀ ℕ)) :
    ∃ v : ι → ℕ, Set.InjOn (Finsupp.weight v) (s : Set (ι →₀ ℕ)) := by
  classical
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  let k (d : ι →₀ ℕ) (i) := (d (e.symm i) : ℤ)
  obtain ⟨N, hN⟩ := (OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.eventually_weight_inj (s.image k)).exists
  let v (i : ι) := N ^ (e i).val
  have hk (d) : OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.weight N (k d) = Finsupp.weight v d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.weight,
      ← Equiv.sum_comp e]
    simp [k, v]
  refine ⟨v, fun d hd d' hd' he => ?_⟩
  have : k d = k d' :=
    hN (Finset.mem_image_of_mem k hd) (Finset.mem_image_of_mem k hd') (by rw [hk, hk, he])
  ext i
  simpa [k] using congrFun this (e i)

private lemma detect [Finite ι] (s : Finset (ι →₀ ℕ)) :
    ∃ v : ι → ℕ, ∀ P : MvPolynomial ι ℂ, P.support ⊆ s → P ≠ 0 → ∃ d, Detected v P d := by
  obtain ⟨v, hv⟩ := has_weight s
  refine ⟨v, fun P hs hP => ?_⟩
  obtain ⟨d, hd⟩ := support_nonempty.mpr hP
  exact ⟨d, hd, fun e he hne eq => hne (hv (hs he) (hs hd) eq)⟩

/-- Mahler measure is continuous on a compact continuous family
of nonzero polynomials with fixed support bound. -/
public lemma continuous_arch {T : Type} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [FirstCountableTopology T] [Finite ι]
    (s : Finset (ι →₀ ℕ)) (P : T → MvPolynomial ι ℂ)
    (hc : Continuous (fun x : T × (ι → ℂ) => eval x.2 (P x.1)))
    (hs : ∀ t, (P t).support ⊆ s) (hn : ∀ t, P t ≠ 0) :
    Continuous (fun t => arch (P t)) := by
  cases nonempty_fintype ι
  obtain ⟨v, hv⟩ := detect s
  let f t θ := (slice v (P t) θ).logMahlerMeasure
  have hd (t) := hv _ (hs t) (hn t)
  have hf : Continuous (Function.uncurry f) :=
    cont_slice v s (fun x : T × (ι → UnitAddCircle) => P x.1)
      (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (fun _ => hs _) (fun _ => hd _) _ continuous_snd
  simp_rw [(slicing _ (hd _)).2.2]
  simpa using continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_univ

private lemma detected [Finite ι] {P : MvPolynomial ι ℂ} (h : P ≠ 0) :
    ∃ v d, Detected v P d := by
  obtain ⟨v, hv⟩ := detect P.support
  exact ⟨v, hv _ Finset.Subset.rfl h⟩

private lemma arch_ae [Fintype ι] {P : MvPolynomial ι ℂ} (h : P ≠ 0) :
    ∀ᵐ θ, eval (phase θ) P ≠ 0 := by
  obtain ⟨v, hv⟩ := detected h
  exact (slicing P hv).1

private lemma arch_int [Fintype ι] (P : MvPolynomial ι ℂ) :
    Integrable (fun θ => log ‖eval (phase θ) P‖) := by
  by_cases h : P = 0
  · subst P
    simp
  obtain ⟨v, hv⟩ := detected h
  exact (slicing P hv).2.1

private lemma split_arch [Fintype ι] [Finite κ] (P : MvPolynomial κ (MvPolynomial ι ℂ)) :
    Integrable (fun θ => arch (P.map (eval (phase θ)))) ∧
    (∫ θ, arch (P.map (eval (phase θ)))) = arch ((sumAlgEquiv ℂ κ ι).symm P) := by
  cases nonempty_fintype κ
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ ι => UnitAddCircle)).symm
  have mp : MeasurePreserving e (volume.prod volume) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  let Q := (sumAlgEquiv ℂ κ ι).symm P
  let L x := log ‖eval (phase (e x)) Q‖
  have hi : Integrable L (volume.prod volume) := mp.integrable_comp_of_integrable (arch_int Q)
  have he (θ) : arch (P.map (eval (phase θ))) = ∫ η, L (η, θ) := by
    rw [arch_val]
    refine integral_congr_ae (.of_forall fun η => ?_)
    have : phase (e (η, θ)) = Sum.elim (phase η) (phase θ) := by ext i; cases i <;> rfl
    beta_reduce
    rw [eval_map]
    unfold L
    rw [this]
    congr 2
    change _ = eval₂Hom (RingHom.id ℂ) _ ((sumAlgEquiv ℂ κ ι).symm P)
    rw [← eval₂Hom_sumAlgEquiv, AlgEquiv.apply_symm_apply]
    rfl
  simp_rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, arch_val]
  exact mp.integral_comp' (fun θ => log ‖eval (phase θ) Q‖)

public theorem ArchMahlerLaws.of_prerequisites : ArchMahlerLaws where
  arch_eq := arch_val
  ae_ne := arch_ae
  integrable_log := arch_int
  integrable_arch P := (split_arch P).1
  integral_arch P := (split_arch P).2
  ae_map_ne {ι κ} _ {P} h := by
    obtain ⟨d, hd⟩ := support_nonempty.mpr h
    filter_upwards [arch_ae (mem_support_iff.mp hd)] with θ hθ e
    exact hθ (by rw [← coeff_map, e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  arch_mul {ι} _ {P Q} hP hQ := by
    cases nonempty_fintype ι
    rw [arch_val, arch_val, arch_val, ← integral_add (arch_int P) (arch_int Q)]
    refine integral_congr_ae ?_
    filter_upwards [arch_ae hP, arch_ae hQ] with θ hp hq
    rw [map_mul, norm_mul, log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hq)]
  arch_C {ι} _ c := by
    cases nonempty_fintype ι
    simp [arch_val]
  arch_rename {ι κ} _ _ {f} hf P := by
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    have mp : MeasurePreserving (fun θ : κ → UnitAddCircle => θ ∘ f) := by
      refine OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.mp_surj (continuous_pi fun _ => continuous_apply _) (fun _ _ => rfl) ?_
      exact fun y => ⟨Function.extend f y 0, funext (hf.extend_apply _ _)⟩
    simp_rw [arch_val, eval_rename]
    exact OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.int_mp mp (cont_eval P).norm.measurable.log.stronglyMeasurable
  exp_arch_le {ι} _ {P} h _ hr := by
    cases nonempty_fintype ι
    rw [arch_val]
    exact exp_integral_log_le (arch_int P) (arch_ae h) hr
  coeff_le_exp_arch {ι} _ {P} d v hv := by
    cases nonempty_fintype ι
    exact lead_le d v hv
  arch_uni {ι} _ P := by
    rw [arch_val, one_eq,
      ← (volume_preserving_piUnique (fun _ : ι => UnitAddCircle)).integral_comp']
    refine integral_congr_ae (.of_forall fun θ => ?_)
    beta_reduce
    congr 2
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id ℂ) (a := phase θ) (f := P)).symm
  exists_weight := has_weight

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
