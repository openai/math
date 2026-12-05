module
public import OAI.Yamabe.Sobolev.HartleyKernel

namespace OAI

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

open UnitAddTorus

lemma unitAddCircle_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

attribute [local instance] unitAddCircle_probability

lemma integrable_torus {E : Type*} [NormedAddCommGroup E] {f : UnitAddTorus ι → E}
    (h : Continuous f) : Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_cas_of_ne_zero {n : ι → ℤ} (hne : n ≠ 0) :
    ∫ t, cas n t = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (n i : ℝ) ≠ 0 := by
    by_contra! h
    exact hne (funext fun j => by exact_mod_cast h j)
  let y : ι → ℝ := Pi.single i ((1/2)/(n i : ℝ))
  have hdeg : 2 * π * ∑ j, (n j : ℝ) * y j = π := by
    simp [y, Pi.single_apply]
    field_simp
  have h := integral_add_right_eq_self (μ := volume) (cas n) (torusQuotient y)
  simp_rw [cas_add_twrap, hdeg, Real.sin_pi, Real.cos_pi, mul_zero,
    add_zero, mul_neg_one, integral_neg] at h
  exact neg_eq_self.mp h

lemma integral_cas (n : ι → ℤ) :
    ∫ t, cas n t = if n = 0 then 1 else 0 := by
  split
  · subst n; simp
  exact integral_cas_of_ne_zero ‹_›

lemma integral_cas_mul_cas (m n : ι → ℤ) :
    ∫ t, cas m t * cas n t = if m = n then 1 else 0 := by
  simp_rw [cas_mul_cas]
  rw [integral_div, integral_sub, integral_add, integral_add, integral_cas, integral_cas,
    integral_cas, integral_cas]
  · simp only [neg_eq_zero, sub_eq_zero, eq_comm (a := n) (b := m)]
    split_ifs <;> norm_num
  all_goals exact integrable_torus (by fun_prop)

lemma hartleyCoefficient_cas (n m : ι → ℤ) :
    hartleyCoefficient (cas n) m = if m = n then 1 else 0 := by
  rw [hartleyCoefficient]
  simp_rw [smul_eq_mul, integral_cas_mul_cas]

def casC (n : ι → ℤ) : C(UnitAddTorus ι,ℝ) := ⟨cas n, continuous_cas _⟩

lemma span_casC_dense :
    (Submodule.span ℝ (Set.range (casC (ι:=ι)))).topologicalClosure = ⊤ := by
  let T := UnitAddTorus ι
  let P := Submodule.span ℂ (Set.range (mFourier (d:=ι)))
  let Q := Submodule.span ℝ (Set.range (casC (ι:=ι)))
  let R : C(T,ℂ) →L[ℝ] C(T,ℝ) :=
    ContinuousLinearMap.compLeftContinuous ℝ T Complex.reCLM
  have hP : (P.restrictScalars ℝ).topologicalClosure = ⊤ := by
    apply top_unique
    change ⊤ ≤ P.topologicalClosure
    rw [span_mFourier_closure_eq_top]

  have hs : Function.Surjective R := by
    intro f
    exact ⟨⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, rfl⟩
  have hsub : (P.restrictScalars ℝ).map R.toLinearMap ≤ Q := by
    have hq (n : ι → ℤ) : casC n ∈ Q := Submodule.subset_span ⟨_, rfl⟩
    rintro _ ⟨g,hg,rfl⟩
    suffices ∀ a : ℂ, R (a • g) ∈ Q by simpa using this 1
    change g ∈ P at hg
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n,rfl⟩ := hz
      intro a
      have : R (a • mFourier n) =
          ((a.re-a.im)/2) • casC n + ((a.re+a.im)/2) • casC (-n) := by
        ext t
        change (a * mFourier n t).re = _ * cas n t + _ * cas (-n) t
        simp only [cas, Complex.mul_re, mFourier_neg, Complex.conj_re, Complex.conj_im]
        ring
      rw [this]
      exact Q.add_mem (Q.smul_mem _ (hq _)) (Q.smul_mem _ (hq _))
    | zero => simp
    | add x y _ _ ih jh =>
      intro a
      erw [smul_add a x y, map_add]
      exact Q.add_mem (ih a) (jh a)
    | smul b _ _ ih =>
      intro a
      rw [smul_smul]
      exact ih _
  exact top_unique <| (hs.denseRange.topologicalClosure_map_submodule hP).ge.trans
    (Submodule.topologicalClosure_mono hsub)

lemma hasSum_hartleyCoefficient_mul_hartleyCoefficient {f g : UnitAddTorus ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n => hartleyCoefficient f n * hartleyCoefficient g n) (∫ t, f t * g t) := by
  let j := ContinuousMap.toLp (E:=ℝ) 2 (volume : Measure (UnitAddTorus ι)) ℝ
  have inn (u v) : inner ℝ (j u) (j v) = ∫ t, u t * v t := by
    unfold j
    rw [ContinuousMap.inner_toLp]
    simp [mul_comm]
  have ho : Orthonormal ℝ (fun n => j (casC n)) := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [inn]
    exact integral_cas_mul_cas i k
  let b := HilbertBasis.mk ho (by
    have h : DenseRange j := ContinuousMap.toLp_denseRange _ _ _ (by simp)
    simpa only [Submodule.map_span, ← Set.range_comp] using!
      (h.topologicalClosure_map_submodule span_casC_dense).ge)
  have he (n) : b n = j (casC n) :=
    congrFun (HilbertBasis.coe_mk _ _) _

  have hb := b.hasSum_inner_mul_inner (j ⟨f,hf⟩) (j ⟨g,hg⟩)
  rw [inn] at hb
  refine hb.congr_fun ?_
  intro n
  rw [he, real_inner_comm, inn, inn]
  rfl

end Yamabe.Sobolev
end
end
end OAI

namespace OAI

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

attribute [local instance] unitAddCircle_probability

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : UnitAddTorus ι → E}

@[simp]
lemma hartleyCoefficient_zero :
    hartleyCoefficient (0 : UnitAddTorus ι → E) = 0 := by
  ext
  simp [hartleyCoefficient]

lemma hartleyCoefficient_add (hf : Continuous f) (hg : Continuous g) :
    hartleyCoefficient (f+g) = hartleyCoefficient f + hartleyCoefficient g := by
  funext n
  simp only [hartleyCoefficient, Pi.add_apply, smul_add]
  exact integral_add (integrable_torus ((continuous_cas n).smul hf))
    (integrable_torus ((continuous_cas n).smul hg))

lemma hartleyCoefficient_neg (f : UnitAddTorus ι → E) :
    hartleyCoefficient (-f) = -hartleyCoefficient f := by
  funext n
  simp [hartleyCoefficient, integral_neg]

lemma hartleyCoefficient_sub (hf : Continuous f) (hg : Continuous g) :
    hartleyCoefficient (f-g) = hartleyCoefficient f - hartleyCoefficient g := by
  rw [sub_eq_add_neg, hartleyCoefficient_add hf hg.neg, hartleyCoefficient_neg, sub_eq_add_neg]

lemma hartleyCoefficient_smul (r : ℝ) (f : UnitAddTorus ι → E) :
    hartleyCoefficient (r • f) = r • hartleyCoefficient f := by
  funext n
  simp only [hartleyCoefficient, Pi.smul_apply]
  simp_rw [smul_comm _ r, integral_smul]

lemma hartleyCoefficient_smul_const [CompleteSpace E] (f : UnitAddTorus ι → ℝ) (e : E) :
    hartleyCoefficient (fun x => f x • e) = fun n => hartleyCoefficient f n • e := by
  funext n
  simp [hartleyCoefficient, smul_smul, integral_smul_const]

lemma hartleyCoefficient_clm [CompleteSpace E] [CompleteSpace F] (hf : Continuous f) (L : E →L[ℝ] F) :
    hartleyCoefficient (fun x => L (f x)) = fun n => L (hartleyCoefficient f n) := by
  funext n
  simp only [hartleyCoefficient]
  simp_rw [← map_smul]
  exact L.integral_comp_comm (integrable_torus ((continuous_cas n).smul hf))

lemma norm_hartleyCoefficient_le (hf : Continuous f) (n : ι → ℤ) :
    ‖hartleyCoefficient f n‖ ≤ 2 * ∫ x, ‖f x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_torus (by fun_prop)) ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cas_le n x) (norm_nonneg _)

/-- Hartley coefficient as a functional on continuous functions. -/
def cfL (n : ι → ℤ) : C(UnitAddTorus ι,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => hartleyCoefficient u n
      map_add' := fun a b => congrFun (hartleyCoefficient_add a.continuous b.continuous) n
      map_smul' := fun a b => congrFun (hartleyCoefficient_smul a b) n } 2 (by
      intro u
      refine (norm_hartleyCoefficient_le u.continuous n).trans ?_
      gcongr
      simpa using integral_mono (μ := volume)
        (integrable_torus u.continuous.norm) (integrable_const ‖u‖)
        (fun x => u.norm_coe_le_norm x))

lemma cfL_apply (n : ι → ℤ) (u : C(UnitAddTorus ι,E)) :
    cfL n u = hartleyCoefficient u n := by unfold cfL; simp

section
variable [FiniteDimensional ℝ E]

private def term (n : ι → ℤ) (e : E) : C(UnitAddTorus ι,E) :=
  ⟨fun x => cas n x • e, (continuous_cas n).smul continuous_const⟩

private theorem synth_exists {a : (ι → ℤ) → E} (ha : Summable a) :
    ∃ u : C(UnitAddTorus ι,E), HasSum (fun n => term n (a n)) u ∧ ⇑u = synthesize a := by
  have hs : Summable (fun n => term n (a n)) := by
    refine .of_norm_bounded (ha.norm.mul_left 2) fun n => ?_
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    change ‖cas n x • a n‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact abs_cas_le n x
  obtain ⟨u,hu⟩ := hs
  refine ⟨u,hu,funext fun x => ?_⟩
  exact ((ContinuousMap.evalCLM ℝ x).hasSum hu).tsum_eq.symm

lemma continuous_synthesize {a : (ι → ℤ) → E} (ha : Summable a) :
    Continuous (synthesize a) := by
  obtain ⟨u, -, hu⟩ := synth_exists ha
  rw [← hu]
  exact u.continuous

lemma hartleyCoefficient_synthesize {a : (ι → ℤ) → E} (ha : Summable a) :
    hartleyCoefficient (synthesize a) = a := by
  obtain ⟨u,hs,hu⟩ := synth_exists ha
  rw [← hu]
  funext m
  apply ((cfL m).hasSum hs).unique
  refine (hasSum_ite_eq m (a m)).congr_fun ?_

  intro n
  simp only [cfL_apply, term, ContinuousMap.coe_mk, hartleyCoefficient_smul_const, hartleyCoefficient_cas]
  by_cases h : m = n
  · simp [h]
  · simp [h,Ne.symm h]

end

theorem parseval_bilinear [FiniteDimensional ℝ E] [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {g : UnitAddTorus ι → F} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n => B (hartleyCoefficient f n) (hartleyCoefficient g n)) (∫ x, B (f x) (g x)) := by
  let b := Module.finBasis ℝ E
  let c (i) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have eq (x : E) (y : F) :
      B x y = ∑ i, c i x * B (b i) y := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    rfl
  rw [show (fun x => B (f x) (g x)) = _ from funext fun _ => eq _ _,
    integral_finsetSum]
  swap; · exact fun i _ => integrable_torus (by fun_prop)
  rw [show (fun n => B (hartleyCoefficient f n) (hartleyCoefficient g n)) = _ from funext fun _ => eq _ _]
  refine hasSum_sum fun i _ => ?_
  simpa only [Function.comp_def, hartleyCoefficient_clm hf (c i), hartleyCoefficient_clm hg (B _)] using
    hasSum_hartleyCoefficient_mul_hartleyCoefficient ((c i).continuous.comp hf) ((B (b i)).continuous.comp hg)

theorem parseval_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v : UnitAddTorus ι → V} (hv : Continuous v) :
    HasSum (fun n => ‖hartleyCoefficient v n‖^2) (∫ x, ‖v x‖^2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact parseval_bilinear (innerSL ℝ) hv hv

/-- Comparison in general finite-dimensional normed target. -/
lemma parseval_comparison (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : UnitAddTorus ι → E, Continuous f →
      Summable (fun n => ‖hartleyCoefficient f n‖^2) ∧
      (∑' n, ‖hartleyCoefficient f n‖^2) ≤ C * (∫ x, ‖f x‖^2) ∧
      (∫ x, ‖f x‖^2) ≤ C * (∑' n, ‖hartleyCoefficient f n‖^2) := by
  let E' := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] E' := .ofFinrankEq (by simp [E'])
  let a := ‖(e : E →L[ℝ] E')‖ ^ 2
  let b := ‖(e.symm : E' →L[ℝ] E)‖ ^ 2
  have ha (x : E) : ‖e x‖^2 ≤ a * ‖x‖^2 := by
    unfold a
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((e : E →L[ℝ] E').le_opNorm x) _

  have hb (x : E) : ‖x‖^2 ≤ b * ‖e x‖^2 := by
    unfold b
    rw [← mul_pow]
    conv_lhs => rw [← e.symm_apply_apply x]
    exact pow_le_pow_left₀ (norm_nonneg _) ((e.symm : E' →L[ℝ] E).le_opNorm (e x)) _
  refine ⟨b * a, by unfold a b; positivity, ?_⟩
  intro f hf
  have hp := parseval_sq ((e : E →L[ℝ] E').continuous.comp hf)
  rw [Function.comp_def, hartleyCoefficient_clm hf (e : E →L[ℝ] E')] at hp
  change HasSum (fun n => ‖e (hartleyCoefficient f n)‖^2) (∫ x, ‖e (f x)‖^2) at hp
  have hs : Summable (fun n => ‖hartleyCoefficient f n‖ ^ 2) :=
    .of_nonneg_of_le (fun n => sq_nonneg _) (fun n => hb (hartleyCoefficient f n)) (hp.summable.mul_left b)
  refine ⟨hs, ?_, ?_⟩
  · rw [mul_assoc]
    apply le_trans (hasSum_le (fun n => hb (hartleyCoefficient f n)) hs.hasSum (hp.mul_left b))
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← integral_const_mul]
    exact integral_mono (integrable_torus (by fun_prop)) (integrable_torus (by fun_prop))
      (fun x => ha (f x))

  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hasSum_le (fun n => ha (hartleyCoefficient f n)) hp (hs.hasSum.mul_left a)) (show 0 ≤ b from sq_nonneg _))
    rw [← integral_const_mul]
    exact integral_mono (integrable_torus (by fun_prop)) (integrable_torus (by fun_prop))
      (fun x => hb (f x))

theorem hartleyCoefficient_ext [FiniteDimensional ℝ E]
    (hf : Continuous f) (hg : Continuous g) (h : hartleyCoefficient f = hartleyCoefficient g) : f = g := by
  obtain ⟨C,-,hC⟩ := parseval_comparison ι E
  have h0 := (hC _ (hf.sub hg)).2.2
  rw [hartleyCoefficient_sub hf hg, h, sub_self] at h0
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero, mul_zero] at h0
  have hn : Continuous (fun x => ‖(f-g) x‖ ^ 2) :=
    (hf.sub hg).norm.pow 2 -- ?
  have he :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (integrable_torus hn)).mp
      (le_antisymm h0 (integral_nonneg (fun x => sq_nonneg _)))
  apply (hf.ae_eq_iff_eq volume hg).mp
  filter_upwards [he] with x hx
  simpa [sub_eq_zero] using hx

end Yamabe.Sobolev

end

end

end OAI
