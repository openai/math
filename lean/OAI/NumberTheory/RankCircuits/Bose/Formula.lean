module

public import OAI.NumberTheory.RankCircuits.Bose.Represent
public import OAI.NumberTheory.RankCircuits.Bose.Hinge
public import OAI.NumberTheory.RankCircuits.Momentum
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Momentum MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

section Real

open Set Real


private lemma kernel_integrable :
    IntegrableOn (fun x => -log (1 - exp (-x))) (Ioi 0) := by
  have pos {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) := by simpa
  have nn {x : ℝ} (hx : 0 < x) : 0 ≤ -log (1 - exp (-x)) :=
    neg_nonneg.mpr (log_nonpos (pos hx).le (sub_le_self _ (exp_pos _).le))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun x => x - log x) (Ioc 0 1) :=
      ((continuous_id.intervalIntegrable _ _).sub intervalIntegral.intervalIntegrable_log').1
    refine hi.integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (nn hx.1)]
    have hl : x * exp (-x) ≤ 1 - exp (-x) := by
      have hv := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
      rw [← exp_add,add_neg_cancel,exp_zero] at hv
      linarith
    have h := log_le_log (mul_pos hx.1 (exp_pos _)) hl
    rw [log_mul hx.1.ne' (exp_pos _).ne', log_exp] at h
    linarith
  · refine ((integrableOn_exp_neg_Ioi 1).integrable.const_mul 2).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have h0 := zero_lt_one.trans hx

    rw [Real.norm_of_nonneg (nn h0)]
    have h2 : 2 * exp (-x) ≤ 1 := by
      rw [exp_neg,← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by linarith [add_one_le_exp x]) (exp_pos _).le
    have h3 : (1 - exp (-x))⁻¹ ≤ 1 + 2*exp (-x) := by
      rw [← one_div]
      exact (div_le_iff₀ (pos h0)).mpr (by nlinarith [exp_pos (-x)])
    linarith [one_sub_inv_le_log_of_pos (pos h0)]

end Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

theorem Heat.formula (L : Heat ι E K S) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E L.T) ∧
      L.U r F = (∫ k, gain r F k ∂ν E L.T) := by
  have := Geo.geometry
  obtain ⟨μ,hμ,h0,hi,hg,hh⟩ := L.represent hf
  suffices e : μ = ν E L.T by rw [← e]; exact ⟨hi,hg.symm⟩
  have h : Hinge.Transform μ (fun x a => L.rate ⟨x,-a⟩) := ⟨h0,hh⟩
  have dd (a b c : ℝ) : a / b / c = a / (b*c) := by ring
  apply h.unique

  · refine ⟨?_,fun x a ha => ⟨integrable_hinge_ν x ha L.pos,?_⟩⟩
    · have hν : ν E L.T {0} = 0 := le_antisymm
        ((ν_le_Λ _ _ _).trans_eq (Λ_singleton_zero _)) bot_le
      simpa [ae_iff,Set.ofPred_eq_eq_singleton] using hν
    · rw [integral_hinge_ν x ha L.pos]
      simp [Heat.rate, hingeCost,neg_div,dd]
  · intro x
    by_cases hx : x = 0
    · simp [Heat.rate,hingeCost,hx]
    have hj := (integrableOn_Ioi_comp_mul_left_iff
      (fun y => -Real.log (1-Real.exp (-y))) 0
      (inv_pos.mpr (mul_pos L.pos (norm_pos_iff.mpr hx)))).mpr (by
        rw [mul_zero]; exact kernel_integrable)
    simpa only [Heat.rate,hingeCost,neg_neg,neg_div,dd,inv_mul_eq_div,IntegrableOn]
      using hj.integrable.const_mul ‖x‖

/-- Temperatures tending to a fixed positive value. -/
theorem Air.formula (A : Air ι E K S) {t : ι → ℝ} {T : ℝ}
    (hp : 0 < T) (ht : Tendsto t A.u (𝓝 T)) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E T) ∧
      Tendsto (fun i => thermal (A.price i) (A.site i) (t i) r F) A.u
        (𝓝 (∫ k, gain r F k ∂ν E T)) :=
  let L : Heat ι E K S := ⟨A,t,T,hp,ht⟩
  ⟨(L.formula hf).1, (L.formula hf).2 ▸ L.tendsto_thermal hf⟩

def Air.const {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y) :
    Air Unit E K S where
  u := pure ()
  site := fun _ => σ
  av := fun _ => v
  width := fun _ => W
  price := fun _ => p
  metric := fun x y => by simpa only [h] using tendsto_const_nhds


/-- Web price formula on any Euclidean slice of a wire price. -/
theorem thermal_formula {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y)
    {r F} (hf : Good r F) {T} (hp : 0 < T) :
    Integrable (gain r F) (ν E T) ∧
      thermal p σ T r F = ∫ k, gain r F k ∂ν E T :=
  let ⟨hi,ht⟩ := (Air.const p σ h).formula hp tendsto_const_nhds hf
  ⟨hi,tendsto_nhds_unique tendsto_const_nhds ht⟩

/-- Model value, on Euclidean space at unit temperature. -/
theorem model_formula {W : Finset E → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (h : ∀ x y, p.d x y = dist x y)
    {r F} (hf : Good r F) :
    model p r F = (↑(∫ k, gain r F k ∂ν E 1) : EReal) := by
  rw [← (thermal_formula p id h hf zero_lt_one).2,
    coe_thermal _ hf _ zero_lt_one]
  have e : billPair (id : E → E) 1 = id := by
    funext p
    simp [billPair]
  rw [e, Finset.image_id]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gain_le_iff (r : Pair E) (F : Finset (Pair E)) (k : E) (s : ℝ) :
    gain r F k ≤ s ↔ 0 ≤ s ∧
      ∀ p ∈ F, ⟪p.site - r.site, k⟫ + p.score - r.score ≤ s := by
  have e (p : Pair E) : linear p k 1 - linear r k 1 =
      ⟪p.site - r.site, k⟫ + p.score - r.score := by
    rw [inner_sub_left,linear,linear]; ring
  simp [gain,excess, Finset.sup'_le_iff,e]

end OAI.NumberTheory.RankCircuits.Bose
