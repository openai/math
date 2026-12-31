module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensionality from short steps

Take any orthonormal family of coordinate combinations `fᵢ` in L² of the
marker law. Then `conj(fᵢ(X₀)) fᵢ(X₁)` are orthonormal by pair independence,
but all have large correlation with the near-identity event of fixed positive
probability. Thus cardinalities are bounded by Bessel. Hence the span of the
support of the marker law is finite-dimensional.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open MeasureTheory.Langlands

open scoped ComplexConjugate
open Module

variable {k : ℕ} {τ : Measure (Outcome k)} {σ : Measure Trial}
    {s : Signal} {δ : ℝ}


namespace Bessel

private def tests (σ : Measure Trial) : Submodule ℂ (Lp ℂ 2 σ) where
  carrier := {f | ∃ l : Trial →L[ℂ] ℂ, f =ᵐ[σ] l}
  zero_mem' := ⟨0, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro f g ⟨l,hl⟩ ⟨m,hm⟩
    exact ⟨l + m, (Lp.coeFn_add ..).trans (hl.add hm)⟩
  smul_mem' := by
    rintro c f ⟨l,hl⟩
    exact ⟨c • l, (Lp.coeFn_smul ..).trans (hl.const_smul c)⟩

private def asCLM (f : tests σ) : Trial →L[ℂ] ℂ := f.2.choose

private theorem ae (f : tests σ) : f.1 =ᵐ[σ] asCLM f := f.2.choose_spec

private theorem int_sq (f : tests σ) : Integrable (fun x => ‖asCLM f x‖ ^ 2) σ :=
  (memLp_two_iff_integrable_sq_norm (asCLM f).continuous.aestronglyMeasurable).mp ((Lp.memLp _).ae_eq (ae f))

private theorem dot (f g : tests σ) :
    (∫ x, inner ℂ (asCLM f x) (asCLM g x) ∂σ) = inner ℂ f g := by
  refine Eq.trans ?_ (L2.inner_def f.1 g.1).symm
  apply integral_congr_ae
  filter_upwards [ae f, ae g] with x hx hy
  rw [hx, hy]

private theorem int_norm (f : tests σ) (h : ‖f‖ = 1) :
    (∫ x, ‖asCLM f x‖ ^ 2 ∂σ) = 1 := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, integral_complex_ofReal,
    Complex.ofReal_inj, h, one_pow] using dot f f

private def duet (f : tests σ) (x : Outcome k) :=
  inner ℂ (asCLM f (x.2 0)) (asCLM f (x.2 1))

private theorem continuous_pitch (j : Fin (k+2)) : Continuous (fun x : Outcome k => x.2 j) :=
  (continuous_apply _).comp continuous_snd

private theorem continuous_ends : Continuous (endpoints (k := k)) :=
  (continuous_pitch 0).prodMk (continuous_pitch 1)

private lemma int_pair (f : Trial → ℝ) (hc : Continuous f)
    (hi : Integrable f σ) :
    Integrable (fun z => f z.1 * f z.2) (prodOrZero σ σ) := by
  by_cases hm : AEMeasurable (fun x => σ.map (Prod.mk x)) σ
  · rw [prodOrZero, bindOrZero_eq_bind hm]
    have hp : Continuous (fun z : Trial × Trial => f z.1 * f z.2) :=
      (hc.comp continuous_fst).mul (hc.comp continuous_snd)
    refine ⟨hp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.lintegral_bind hm hp.measurable.enorm.aemeasurable]
    simp_rw [lintegral_map hp.measurable.enorm measurable_prodMk_left,
      enorm_mul, lintegral_const_mul _ hc.measurable.enorm,
      lintegral_mul_const _ hc.measurable.enorm]
    exact ENNReal.mul_lt_top hi.2 hi.2
  · simp [prodOrZero, bindOrZero, mapOrZero_eq_zero hm]

private theorem mem (hi : τ.map endpoints = prodOrZero σ σ) (f : tests σ) :
    MemLp (duet f) 2 τ := by
  rw [memLp_two_iff_integrable_sq_norm ((show Continuous (duet (k := k) f) from
    ((asCLM f).continuous.comp (continuous_pitch 0)).inner
      ((asCLM f).continuous.comp (continuous_pitch 1))).aestronglyMeasurable)]
  have h := int_pair _ ((asCLM f).continuous.norm.pow 2) (int_sq f)
  rw [← hi] at h
  simp_rw [duet, RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow]
  exact (h.comp_measurable continuous_ends.measurable).congr (.of_forall fun _ => mul_comm _ _)

private def kernel (hi : τ.map endpoints = prodOrZero σ σ) (f : tests σ) : Lp ℂ 2 τ :=
  (mem hi f).toLp _

private theorem kernel_dot [IsProbabilityMeasure σ]
    (hi : τ.map endpoints = prodOrZero σ σ) (f g : tests σ) :
    inner ℂ (kernel hi f) (kernel hi g) = inner ℂ g f * inner ℂ f g := by
  rw [L2.inner_def, ← dot g, ← dot f, ← integral_prod_mul, ← hi.trans prodOrZero_eq_prod,
    integral_map continuous_ends.aemeasurable (by
      apply Continuous.aestronglyMeasurable
      exact (((asCLM g).continuous.comp continuous_fst).inner
        ((asCLM f).continuous.comp continuous_fst)).mul
          (((asCLM f).continuous.comp continuous_snd).inner
            ((asCLM g).continuous.comp continuous_snd)))]
  apply integral_congr_ae
  filter_upwards [(mem hi f).coeFn_toLp, (mem hi g).coeFn_toLp] with x hf hg
  rw [kernel, kernel, hf, hg]
  simp only [duet, endpoints, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

private def event (k : ℕ) (δ : ℝ) : Set (Outcome k) :=
  Prod.fst ⁻¹' Metric.ball 1 δ

private theorem me : MeasurableSet (event k δ) := measurable_fst measurableSet_ball

private theorem pitch [IsProbabilityMeasure σ] [IsProbabilityMeasure s.μ]
    (h : Scene s δ σ τ) (f : tests σ) (hf : ‖f‖ = 1) (j : Fin (k+2)) :
    Integrable (fun x => ‖asCLM f (x.2 j)‖ ^ 2) (τ.restrict (event k δ)) ∧
    (∫ x in event k δ, ‖asCLM f (x.2 j)‖ ^ 2 ∂τ) = s.μ.real (Metric.ball 1 δ) := by
  constructor
  · have t := (int_sq f).comp_snd (μ := s.μ)
    rw [← h.single_eq_prod j] at t
    exact (t.comp_measurable ((continuous_fst.prodMk (continuous_pitch j)).measurable)).restrict
  · have t := setIntegral_prod_mul (μ := s.μ) (ν := σ) (fun _ => 1)
      (fun x => ‖asCLM f x‖ ^ 2) (Metric.ball 1 δ) univ
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, setIntegral_univ, int_norm f hf,
      prod_univ] at t
    rw [← h.single_eq_prod j, setIntegral_map (measurable_fst measurableSet_ball) (by
      apply Continuous.aestronglyMeasurable
      exact ((asCLM f).continuous.comp continuous_snd).norm.pow 2)
      (continuous_fst.prodMk (continuous_pitch j)).aemeasurable] at t
    exact t

private theorem corr [IsProbabilityMeasure σ] [IsProbabilityMeasure s.μ]
    (h : Scene s δ σ τ) (hi : τ.map endpoints = prodOrZero σ σ)
    (f : tests σ) (hf : ‖f‖ = 1) :
    3/4 * s.μ.real (Metric.ball 1 δ) ≤
      RCLike.re (∫ x in event k δ, duet f x ∂τ) := by
  have := h.prob
  have i := ((mem hi f).integrable (by norm_num)).restrict (s := event k δ)
  have b := pitch h f hf
  have b0 j := (b j).1
  have b1 j := (b j).2
  have point : ∀ᵐ x ∂τ.restrict (event k δ),
      2 * (k+2 : ℝ) * (‖asCLM f (x.2 0)‖ ^ 2 - 2 * RCLike.re (duet f x) +
        ‖asCLM f (x.2 1)‖ ^ 2) ≤ ∑ j, ‖asCLM f (x.2 j)‖ ^ 2 := by
    rw [ae_restrict_iff' me]
    filter_upwards [h.near] with x hx hn
    have gate : ‖x.1 - 1‖ < δ := by rw [← dist_eq_norm]; exact hn
    rw [duet, ← norm_sub_sq]
    exact hx gate (asCLM f)
  have t := integral_mono_ae
    (by exact (((b0 0).sub (i.re.const_mul _)).add (b0 1)).const_mul _)
    (integrable_finsetSum _ fun _ _ => b0 _) point
  rw [integral_const_mul, integral_add _ (b0 1), integral_sub (b0 0) (i.re.const_mul _),
    integral_const_mul, integral_re i, integral_finsetSum _ (fun _ _ => b0 _)] at t
  · simp [b1] at t ⊢
    exact le_of_mul_le_mul_left (by linarith) (show 0 < (k+2 : ℝ) by positivity)
  · exact (b0 0).sub (i.re.const_mul _)

private theorem basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (h : n ≤ Module.rank ℂ E) : ∃ f : Fin n → E, Orthonormal ℂ f := by
  obtain ⟨v,hv⟩ := Module.le_rank_iff.mp h
  have e := finrank_span_eq_card hv
  rw [Fintype.card_fin] at e
  have := Module.Finite.span_of_finite ℂ (finite_range v)
  let b := stdOrthonormalBasis ℂ (Submodule.span ℂ (range v))
  exact ⟨fun i => (b (finCongr e.symm i)).val,
    orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp (b.orthonormal.comp _
      (finCongr e.symm).injective))⟩

private theorem finite [IsProbabilityMeasure σ] (hs : s.Valid) (hd : 0 < δ)
    (h : Scene s δ σ τ) (hi : τ.map endpoints = prodOrZero σ σ) :
    FiniteDimensional ℂ (tests σ) := by
  have := h.prob
  have := hs.prob
  let z : Lp ℂ 2 τ := indicatorConstLp 2 (me (δ := δ)) (measure_ne_top _ _) 1
  let c := 3/4 * s.μ.real (Metric.ball 1 δ)
  have cp : 0 < c := mul_pos (by norm_num) (ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hs.support _ (Metric.ball_mem_nhds _ hd)).ne'
    (measure_ne_top _ _))
  obtain ⟨n,hn⟩ := exists_nat_gt (‖z‖ ^ 2 / c^2)
  apply Module.rank_lt_aleph0_iff.mp
  refine lt_trans ?_ (Cardinal.natCast_lt_aleph0 (n := n))
  by_contra! hr
  obtain ⟨f,hf⟩ := basis hr
  have on : Orthonormal ℂ (fun i => kernel hi (f i)) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [kernel_dot, orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf]
    by_cases e : i = j
    · simp [e]
    · simp [e]
  apply hn.not_ge
  rw [le_div_iff₀ (by positivity), ← Fintype.card_fin n, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  -- card Fin n
  refine le_trans ?_ (on.sum_inner_products_le (s := Finset.univ) z)
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ cp.le ?_ _
  rw [norm_inner_symm, L2.inner_indicatorConstLp_one]
  have e := setIntegral_congr_ae me (μ := τ) (s := event k δ)
    ((mem hi (f i)).coeFn_toLp.mono fun _ a _ => a)
  rw [kernel, e]
  exact (corr h hi _ (hf.norm_eq_one i)).trans (RCLike.re_le_norm _)

private theorem agree {a b : Trial →L[ℂ] ℂ} (x : Submodule.span ℂ σ.support)
    (h : a =ᵐ[σ] b) : a x = b x := by
  have e := Measure.support_subset_of_isClosed (isClosed_eq a.continuous b.continuous) h
  exact (Submodule.span_le.mpr (show σ.support ⊆ LinearMap.eqLocus a.toLinearMap b from e)) x.2

private def eval (σ : Measure Trial) :
    (Submodule.span ℂ σ.support) →ₗ[ℂ] Dual ℂ (tests σ) where
  toFun x :=
    { toFun f := asCLM f x
      map_add' f g := agree (b := asCLM f + asCLM g) x <|
        (ae _).symm.trans ((Lp.coeFn_add ..).trans ((ae f).add (ae g)))
      map_smul' c f := agree (b := c • asCLM f) x <|
        (ae _).symm.trans ((Lp.coeFn_smul ..).trans ((ae f).const_smul c)) }
  map_add' x y := LinearMap.ext fun f => (asCLM f).map_add x y
  map_smul' c x := LinearMap.ext fun f => (asCLM f).map_smul c x

end Bessel

open Bessel

theorem Scene.finite [IsProbabilityMeasure σ] (hs : s.Valid) (hd : 0 < δ)
    (h : Scene s δ σ τ) (hi : τ.map endpoints = σ.prod σ) (sq : Square σ) :
    FiniteDimensional ℂ (Submodule.span ℂ σ.support) := by
  have := Bessel.finite hs hd h (hi.trans prodOrZero_eq_prod.symm)
  refine FiniteDimensional.of_injective (eval σ) ?_
  intro x y e
  ext i : 2
  let l : Trial →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have m : MemLp l 2 σ := (memLp_two_iff_integrable_sq_norm l.continuous.aestronglyMeasurable).mpr (sq i)
  let f : tests σ := ⟨m.toLp _, l, m.coeFn_toLp⟩
  have eq : l =ᵐ[σ] asCLM f := m.coeFn_toLp.symm.trans (ae f)
  change l x = l y
  rw [agree x eq, agree y eq]
  exact DFunLike.congr_fun e f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
