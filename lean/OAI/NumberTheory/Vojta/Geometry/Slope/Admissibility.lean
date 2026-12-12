module

public import OAI.NumberTheory.Vojta.Geometry.Slope.QuotientSeminorm

/-!
# Admissibility of adelic metrics

The local bounds and determinant calculations integrate over the place space.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace GloballyValuedField

lemma aemeasurable (G : GloballyValuedField K V) (x : K) : AEMeasurable (fun v => G.abs v x) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [Real.exp_log (AbsoluteValue.pos _ hx)] using (G.integrable x).aemeasurable.exp

lemma ae_int (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ n : ℤ, (n : K) ≠ 0 → G.abs v n = 1 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
  have h : 0 ≤ -(fun v => Real.log (G.abs v n)) := fun v =>
    neg_nonneg.mpr <| Real.log_nonpos ((G.abs v).nonneg _)
      ((G.nonarch v).apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _))
  have h0 := (integral_eq_zero_iff_of_nonneg h (G.integrable n).neg).mp
    (by simp [integral_neg, G.prod_eq])
  filter_upwards [h0] with v hv
  apply Real.log_injOn_pos ((G.abs v).pos hn) (by simp)
  simpa using hv

lemma ae_rat [CharZero K] (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ r : ℚ, r ≠ 0 → G.abs v (r : K) = 1 := by
  filter_upwards [G.ae_int] with v hv r hr
  rw [Rat.cast_def, map_div₀]
  rw [hv _ (by exact_mod_cast Rat.num_ne_zero.mpr hr)]
  simpa using hv r.den (by exact_mod_cast Rat.den_ne_zero r)

lemma aemeasurable_of_countable (G : GloballyValuedField K V) {f : V → ℝ}
    (h : Countable K → AEMeasurable f G.μ) : AEMeasurable f G.μ := by
  rcases G.small with h'|h'
  · exact h h'
  · exact Measurable.aemeasurable (fun _ _ => h' _)

end GloballyValuedField

namespace AdelicMetric.Good

variable {m : AdelicMetric G E}

lemma comp (hm : m.Good) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (m.comp f).Good where
  measurable x := hm.measurable (f x)
  bounded x := hm.bounded (f x)
  lower l := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp g)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv x
    have hl : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [AdelicMetric.comp, UltrametricSeminorm.comp_apply, LinearMap.comp_apply, hl] using hv (f x)

lemma sub (hm : m.Good) (S : Submodule K E) : (m.sub S).Good :=
  hm.comp _ S.injective_subtype

lemma ae_nd [FiniteDimensional K E] (hm : m.Good) :
    ∀ᵐ v ∂G.μ, (m v).Nondegenerate := by
  let b := Module.finBasis K E
  choose r _ h using fun i => hm.lower (b.coord i)
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact (m v).nd_of_lower b fun i => ⟨_, hv i⟩

lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x

lemma integrable [FiniteDimensional K E] (hm : m.Good) (x : E) :
    Integrable (fun v => Real.log (m v x)) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨r, hr, h⟩ := hm.bounded x
  obtain ⟨s, hs, h'⟩ := hm.lower l
  refine integrable_of_le_of_le (hm.measurable x).log.aestronglyMeasurable ?_ ?_ hs.neg hr
  · filter_upwards [h', hm.ae_nd] with v hv hd
    apply (Real.le_log_iff_exp_le (hd.pos hx)).mpr
    simpa [hl, mul_comm, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] using hv x
  · filter_upwards [h, hm.ae_nd] with v hv hd
    exact (Real.log_le_iff_le_exp (hd.pos hx)).mpr hv

lemma aemeasurable_det [FiniteDimensional K E] [Fintype ι] (hm : m.Good)
    (x : ι → E) : AEMeasurable (fun v => (m v).det x) G.μ := by
  classical
  apply G.aemeasurable_of_countable
  intro h
  have : Countable E := (finBasis K E).equivFun.injective.countable
  have : Countable (Basis ι K E) :=
    Function.Injective.countable (f := fun b : Basis ι K E => (⇑b)) DFunLike.coe_injective
  simp only [UltrametricSeminorm.det_def]
  exact AEMeasurable.iInf fun b => (G.aemeasurable _).mul
    (Finset.aemeasurable_fun_prod _ fun i _ => hm.measurable _)

variable [FiniteDimensional K E] [Fintype ι]

lemma ae_det_pos (hm : m.Good) (b : Basis ι K E) :
    ∀ᵐ v ∂G.μ, 0 < (m v).det b := by
  filter_upwards [hm.ae_nd] with v hv
  exact hv.det_pos (G.nonarch v) b

lemma integrable_det (hm : m.Good) (b : Basis ι K E) :
    Integrable (fun v => Real.log ((m v).det b)) G.μ := by
  choose r hr h using fun i => hm.lower (b.coord i)
  have hi : Integrable (fun v => ∑ i, r i v) G.μ := integrable_finsetSum _ fun i _ => hr i
  have hj : Integrable (fun v => ∑ i, Real.log (m v (b i))) G.μ :=
    integrable_finsetSum _ fun _ _ => hm.integrable _
  refine integrable_of_le_of_le (hm.aemeasurable_det b).log.aestronglyMeasurable ?_ ?_ hi.neg hj
  · filter_upwards [ae_all_iff.mpr h, hm.ae_det_pos b] with v hv hd
    apply (Real.le_log_iff_exp_le hd).mpr
    rw [Pi.neg_apply, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
      Real.exp_sum]
    exact (m v).det_lower (G.nonarch v) b _ (fun _ => (Real.exp_pos _).le) hv
  · filter_upwards [hm.ae_nd, hm.ae_det_pos b] with v hv hd
    apply (Real.log_le_iff_le_exp hd).mpr
    exact ((m v).det_basis_le b).trans_eq (by simp [Real.exp_sum,
      Real.exp_log (hv.pos (b.ne_zero _))])

lemma deg_eq (hm : m.Good) (b : Basis ι K E) :
    m.deg = - ∫ v, Real.log ((m v).det b) ∂G.μ := by
  classical
  let c := finBasis K E
  let e := c.indexEquiv b
  let a := c.reindex e
  have hc (v) : (m v).det c = (m v).det a :=
    by simpa [a] using ((m v).det_reindex c e.symm).symm
  have h : (fun v => Real.log ((m v).det c)) =ᵐ[G.μ]
      fun v => Real.log (G.abs v (b.det a)) + Real.log ((m v).det b) := by
    filter_upwards [hm.ae_det_pos b] with v hv
    rw [hc, (m v).det_eq a b, Real.log_mul
      ((G.abs v).pos (b.isUnit_det a).ne_zero).ne' hv.ne']
  change - (∫ v, Real.log ((m v).det c) ∂G.μ) = _
  rw [integral_congr_ae h, integral_add (G.integrable _) (hm.integrable_det b), G.prod_eq,
    zero_add]

lemma deg_comp [FiniteDimensional K F] (hm : m.Good) (e : F ≃ₗ[K] E) :
    (m.comp e.toLinearMap).deg = m.deg := by
  let b := finBasis K F
  rw [hm.deg_eq (b.map e), AdelicMetric.deg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg Real.log
    ((m v).det_comp_equiv e b))

lemma deg_le {n : AdelicMetric G E} (hm : m.Good) (hn : n.Good)
    (h : ∀ᵐ v ∂G.μ, ∀ x, m v x ≤ n v x) : n.deg ≤ m.deg := by
  unfold AdelicMetric.deg
  apply neg_le_neg
  apply integral_mono_ae (hm.integrable_det _) (hn.integrable_det _)
  filter_upwards [h, hm.ae_det_pos (finBasis K E)] with v hv hd
  exact Real.log_le_log hd (UltrametricSeminorm.det_mono hv _)

lemma deg_eq_of_equiv [FiniteDimensional K F] {n : AdelicMetric G F}
    (hm : m.Good) (hn : n.Good) (e : E ≃ₗ[K] F)
    (h : ∀ᵐ v ∂G.μ, ∀ x, n v (e x) = m v x) :
    m.deg = n.deg := by
  rw [← hn.deg_comp e]
  refine le_antisymm ((hn.comp e.toLinearMap e.injective).deg_le hm ?_)
    (hm.deg_le (hn.comp e.toLinearMap e.injective) ?_)
  · filter_upwards [h] with v hv x
    exact (hv x).le
  · filter_upwards [h] with v hv x
    exact (hv x).ge

lemma deg_sub_top (hm : m.Good) : (m.sub ⊤).deg = m.deg :=
  hm.deg_comp (Submodule.topEquiv ..)

lemma deg_zero [Subsingleton E] (hm : m.Good) : m.deg = 0 := by
  have : IsEmpty (Fin (finrank K E)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let b := finBasis K E
  rw [hm.deg_eq b]
  have h (v) : (m v).det b = 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b (fun _ i => isEmptyElim i)]
    simp
  simp [h]

omit [FiniteDimensional K E] in
lemma deg_sub_bot (hm : m.Good) : (m.sub ⊥).deg = 0 := (hm.sub _).deg_zero

open OAI.NumberTheory.Transcendence.Arith

lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb

lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)

lemma deg_sub_quotient (hm : m.Good) (S : Submodule K E) :
    m.deg = (m.sub S).deg + (m.quotient S.mkQ S.mkQ_surjective).deg := by
  exact hm.deg_exact _ _ S.injective_subtype _ (fun x => by simp)

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
