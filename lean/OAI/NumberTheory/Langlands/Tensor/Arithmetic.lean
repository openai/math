module

public import OAI.NumberTheory.Langlands.Tensor.ResultsAdelic
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.HeightLocal

/-!
# Thermal prices and arithmetic

Supplement for reading P7 statements from P1 results:
`AdelicComparison.Local.thermal` to explicitly use the induced
laws at a scale, etc.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open Langlands

open scoped Classical BigOperators

open MeasureTheory

variable {X K : Type} [Field K] {r : ℝ}

theorem Price.continuous_to_rescale [SMul ℝ X] (hr : 0 ≤ r) :
    Continuous fun p : Price X K => p.rescale r :=
  (continuous_scale hr).comp (continuous_along _)

namespace AdelicComparison.Local

variable [NumberField K] {H : Price X K} {v : Place K}
    {V : Venue v} {μ : ProbabilityMeasure (Price X V.L)}

section

variable [PseudoMetricSpace X] [SMul ℝ X]

/-- Bounded scaled evaluations on support. -/
theorem bounded (h : Local H V μ) (hr : 0 < r)
    {α} [Finite α] (A : Format X α) (t : α → V.L) :
    ∃ C, ∀ q ∈ μ.toMeasure.support, ‖((q.rescale r).eval A t).unbotD 0‖ ≤ C := by
  apply h.compact.exists_bound_of_continuousOn
  refine (Price.continuousOn_eval_real (τ := V.tariff.times r hr) A t
    (s := (·.rescale r) '' μ.toMeasure.support) ?_).comp
      (Price.continuous_to_rescale hr.le).continuousOn (Set.mapsTo_image ..)
  rintro _ ⟨q,hq,rfl⟩
  exact (h.scaled _ hq _ hr).toWeakLaw

end

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Thermal laws at each scale, induced from the common sample
by P1 scaling. All individual conclusions apply throughout support
(as support is contained in the image of support). Integral
of each price under this law is exactly the one appearing in
`AdelicComparison`, which integrates over the original sample. -/
theorem thermal (h : Local H V μ)
    (hs : Price.Stationary μ (translations X)) (hr : 0 < r) :
    ∃ ν : ProbabilityMeasure (Price X V.L),
      ν.toMeasure = μ.toMeasure.map (·.rescale r) ∧
      ν.toMeasure.InnerRegular ∧ Price.Stationary ν (translations X) ∧
      ν.toMeasure.support ⊆ (·.rescale r) '' μ.toMeasure.support ∧
      ∀ {α} [Finite α] (A : Format X α) (t : α → V.L),
        Integrable (fun q => (q.eval A t).unbotD 0) ν.toMeasure ∧
          ∫ q, (q.eval A t).unbotD 0 ∂ν.toMeasure =
            ∫ q, ((q.rescale r).eval A t).unbotD 0 ∂μ.toMeasure := by
  let := h.radon
  have hc : Continuous (fun q : Price X V.L => q.rescale r) :=
    Price.continuous_to_rescale hr.le
  let ν := μ.map (·.rescale r)
  let s := (·.rescale r) '' μ.toMeasure.support
  have ks : IsCompact s := h.compact.image hc
  have m : s ∈ ae ν.toMeasure := by
    change μ.toMeasure.map _ (sᶜ) = 0
    rw [Measure.map_apply hc.measurable ks.isClosed.measurableSet.compl]
    exact show ∀ᵐ q ∂μ.toMeasure, q.rescale r ∈ s from
      h.mass.mono fun q hq => ⟨_,hq,rfl⟩
  refine ⟨ν,rfl,Measure.InnerRegular.map_of_continuous hc,?_,
    Measure.support_subset_of_isClosed ks.isClosed m,?_⟩
  · rintro _ ⟨u,rfl⟩
    have e : (·.along (· + u)) ∘ (fun q : Price X V.L => q.rescale r) =
        (·.rescale r) ∘ (·.along (· + r⁻¹ • u)) := by
      funext q
      refine Price.ext (fun A t => ?_)
      simp [Format.map_map, Function.comp_def, smul_add]
    change (μ.toMeasure.map _).map _ = μ.toMeasure.map _
    rw [Measure.map_map (Price.continuous_along _).measurable hc.measurable, e,
      ← Measure.map_map hc.measurable (Price.continuous_along _).measurable, hs _ ⟨_,rfl⟩]
  · intro α _ A t
    have hi : Integrable (fun q => (q.eval A t).unbotD 0) ν.toMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem m]
      refine ContinuousOn.integrableOn_compact ks
        (Price.continuousOn_eval_real (τ := V.tariff.times r hr) _ _ ?_)
      rintro _ ⟨q,hq,rfl⟩; exact (h.scaled _ hq _ hr).toWeakLaw
    exact ⟨hi,integral_map hc.measurable.aemeasurable hi.aestronglyMeasurable⟩

end AdelicComparison.Local

variable [NumberField K]

/-- Use any complex embedding inducing the place. -/
def Venue.atComplex (v : NumberField.InfinitePlace K) (f : K →+* ℂ)
    (hf : ∀ x, ‖f x‖ = v.toPlace.abv x) :
    Venue v.toPlace where
  L := ℂ
  f := f
  tariff := .infinite (.id ℂ) 1 one_pos
  abs _ := rfl
  scale := rfl
  realizes := ⟨hf,by intro w h; cases h⟩

namespace AdelicComparison.Local

variable [PseudoMetricSpace X] [SMul ℝ X]
    {H : Price X K} {v : FinPlace K}
    {V : Venue v.toPlace} {μ : ProbabilityMeasure (Price X V.L)}
    {α : Type} [Finite α]

/-- Finite-place inequality on integral inputs. -/
theorem integral_bound (h : Local H V μ) (hr : 0 < r)
    (A : Format X α) {t : α → K} (ht : ∀ i, v.toPlace.abv (t i) ≤ 1) :
    ∀ q ∈ μ.toMeasure.support, (q.rescale r).eval A (V.f ∘ t) ≤ H.eval A t := by
  intro q hq
  by_cases hz : t = 0
  · have e : V.f ∘ t = 0 := by ext; simp [hz]
    exact ((h.scaled q hq r hr).bot_iff.mpr e).trans_le bot_le
  have s : (↑(r * v.toPlace.logF t) : WithBot ℝ) ≤ 0 :=
    WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (v.logF_nonpos_iff.mpr ht))
  exact (h.bound q hq r hr A t hz).trans (add_le_of_nonpos_right s)

/-- Term in product inequality is nonpositive at a finite place
of integrality. -/
theorem term_nonpos (h : Local H V μ) (hr : 0 < r)
    (A : Format X α) {t : α → K} (hz : t ≠ 0) (ht : ∀ i, v.toPlace.abv (t i) ≤ 1) :
    v.toPlace.weight *
      ((∫ q, ((q.rescale r).eval A (V.f ∘ t)).unbotD 0 ∂μ.toMeasure)
        - (H.eval A t).unbotD 0) ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos v.toPlace.weight_pos.le (sub_nonpos.mpr ?_)
  have nz : V.f ∘ t ≠ 0 := by
    intro hn; apply hz; funext i
    apply V.f.injective; simpa using congrFun hn i
  refine (integral_mono_ae (h.integrable r hr A (V.f ∘ t))
    (integrable_const ((H.eval A t).unbotD 0)) ?_).trans_eq (by simp)
  filter_upwards [h.mass] with q hq
  have b := h.integral_bound hr A ht q hq
  have ne : (q.rescale r).eval A (V.f ∘ t) ≠ ⊥ := (h.scaled q hq r hr).bot_iff.not.mpr nz
  have ne' : H.eval A t ≠ ⊥ := (bot_lt_iff_ne_bot.mpr ne).trans_le b |>.ne_bot
  exact WithBot.coe_le_coe.mp (by simpa only [coe_unbotD ne,coe_unbotD ne'])

end AdelicComparison.Local

/-!
## Joint samples

That the quantification over number fields really covers all arrays
over the algebraic closure in P1 `tensor:joint`.
 -/

theorem Joint.exists_numberField
    {A : Type} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    {α : Type} [Finite α] (t : α → A) (ht : t ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (j : K →+* A) (u : α → K), u ≠ 0 ∧ j ∘ u = t := by
  let K := IntermediateField.adjoin ℚ (Set.range t)
  have num : NumberField K := by
    have : FiniteDimensional ℚ K :=
      IntermediateField.finiteDimensional_adjoin
        (S := Set.range t) (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact {}
  let u : α → K := fun i =>
    ⟨t i, IntermediateField.subset_adjoin ℚ _ ⟨_,rfl⟩⟩
  refine ⟨K,inferInstance,num,K.val.toRingHom,u,?_,rfl⟩
  intro h; apply ht; funext i
  exact congrArg (fun x : K => (x : A)) (congrFun h i)

end OAI.NumberTheory.Langlands.Tensor
