module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnfold
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalPure
public import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Global Tate: continuation, poles, functional equation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.MeasureTheory Filter MerUnits
open scoped NNReal Topology

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

/-- Denominator clearing both possible poles. -/
@[expose] def denom : MerUnits := X.translate χ.param * X.translate (χ.param - 1)

theorem entireOrderOne_denom : χ.denom.EntireOrderOne :=
  (entireOrderOne_X.translate _).mul (entireOrderOne_X.translate _)

theorem denom_apply (s : ℂ) : χ.denom s = (s + χ.param) * (s + χ.param - 1) := by
  rw [denom, mul_apply ((entireOrderOne_X.translate _).ord_nonneg s)
    ((entireOrderOne_X.translate _).ord_nonneg s)]
  simp [← add_sub_assoc]

private theorem denom_ne {s : ℂ} (hs : s.re + χ.exponent < 0 ∨ 1 < s.re + χ.exponent) :
    χ.denom s ≠ 0 := by
  rw [denom_apply]
  apply mul_ne_zero <;> intro h <;>
    have := congrArg Complex.re h <;> simp [re_param] at this <;> rcases hs with h | h <;> linarith

private theorem ord_denom (s : ℂ) :
    χ.denom.ord s = if χ.param = -s ∨ χ.param = 1-s then 1 else 0 := by
  simp only [denom, ord_mul, ord_translate, ord_X]
  split_ifs <;> grind

structure TateData (F : Type) [Field F] [NumberField F] where
  μ : Measure (Idele F)
  ν : Measure (Idele F)
  c : ℝ≥0
  pos : 0 < c
  law : UnfoldLaw μ ν c
  f : HeckeChar F → Adele F → ℂ
  g : HeckeChar F → Adele F → ℂ
  pair (χ : HeckeChar F) : CanonicalPair μ χ (f χ) (g χ)
  eps (χ : HeckeChar F) : χ.epsilon.HasExponent (Real.log χ.euler.conductor)
  eps_eq (χ : HeckeChar F) : χ.epsilon = const χ.rootNumber *
    (χ.euler.conductorFactor.reflect 1 / χ.euler.conductorFactor)

namespace TateData

open Langlands

variable (d : TateData F)
include d

@[expose] def num (s : ℂ) : ℂ :=
  χ.denom s * (χ.tail d.μ (d.f χ) s + χ⁻¹.tail d.μ (d.g χ) (1-s)) -
    d.f χ 0 * χ.poleCoeff d.c * (s + χ.param - 1) +
    d.g χ 0 * χ.poleCoeff d.c * (s + χ.param)

private theorem analyticAt_num (s : ℂ) : AnalyticAt ℂ (d.num χ) s := by
  refine (((χ.entireOrderOne_denom.analyticAt _).mul
    (((d.pair χ).good_f.analyticAt_tail _ _).add ?_)).sub ?_).add ?_
  · exact ((d.pair χ).good_g.analyticAt_tail _ (1-s)).comp (by fun_prop)
  all_goals fun_prop

private theorem num_eq {s : ℂ} (hs : χ.denom s ≠ 0) :
    d.num χ s = χ.denom s * χ.zetaExpr d.μ d.c (d.f χ) (d.g χ) s := by
  rw [denom_apply, mul_ne_zero_iff] at hs
  rw [num, zetaExpr, denom_apply]
  field_simp [hs.1, hs.2]

private theorem right {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    d.num χ s = χ.denom s * (χ.euler.archFactor s * χ.euler.eulerProduct s) := by
  have p := d.pair χ
  rw [d.num_eq χ (χ.denom_ne (.inr hs)),
    χ.zetaExpr_eq d.law p.toPoissonPair p.good_f p.good_g hs, p.zeta hs]

private theorem num_ne : ∃ s : ℂ, d.num χ s ≠ 0 := by
  let s : ℂ := 2 - χ.param
  have hs : 1 < s.re + χ.exponent := by simp [s, re_param]
  refine ⟨s, ?_⟩
  rw [d.right χ hs]
  exact mul_ne_zero (χ.denom_ne (.inr hs)) (mul_ne_zero
    (χ.archFactor_ne_zero (one_pos.trans hs)) (χ.eulerProduct_ne_zero hs))

private def numerator : MerUnits := ofEntire _ (d.analyticAt_num χ) (d.num_ne χ)

private theorem continues :
    χ.euler.Continues (d.numerator χ / χ.denom / χ.euler.archFactor) := by
  refine ⟨⟨_,χ.hasGrowth⟩,?_⟩
  have ht : ∀ᶠ s : ℂ in comap Complex.re atTop, 1 - χ.exponent < s.re :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [ht] with s hs
  have hs' := sub_lt_iff_lt_add.mp hs
  have hd := χ.denom_ne (.inr hs')
  have ha := χ.archFactor_ne_zero (one_pos.trans hs')
  rw [div_apply _ ha, div_apply _ hd, numerator, ofEntire_apply, d.right χ hs',
    mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ ha]

theorem continuation : χ.euler.HasContinuation := (d.continues χ).hasContinuation

theorem denom_LStar (s : ℂ) : (χ.denom * χ.LStar) s = d.num χ s := by
  have he : χ.denom * χ.LStar = d.numerator χ := by
    rw [LStar, (d.continues χ).L_eq]
    simp
  rw [he]; rfl

theorem ord_nonneg (s : ℂ) : 0 ≤ (χ.denom * χ.LStar).ord s := by
  rw [ord_nonneg_iff, funext (d.denom_LStar χ)]
  exact d.analyticAt_num χ s

private theorem LStar_right {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    χ.LStar s = χ.euler.archFactor s * χ.euler.eulerProduct s := by
  rw [LStar, mul_apply_left (χ.archFactor_ne_zero (one_pos.trans hs)),
    (d.continuation χ).L_apply χ.hasGrowth (by linarith)]

theorem LStar_FE : χ.LStar = χ.epsilon * χ⁻¹.LStar.reflect 1 := by
  apply eq_of_eventuallyEq (z := -1 - χ.param)
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] (-1 - χ.param), s.re < -χ.exponent :=
    nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (by simp [re_param]; linarith)))
  filter_upwards [hn] with s hs
  have hs' : s.re + χ.exponent < 0 := by linarith
  have hd := χ.denom_ne (.inl hs')
  have he := (ord_eq_zero_iff _ _).mp ((d.eps χ).ord s)
  rw [mul_apply_left he, reflect_apply, d.LStar_right χ⁻¹
    (by rw [exponent_inv, Complex.sub_re, Complex.one_re]; linarith)]
  have p := d.pair χ
  apply mul_left_cancel₀ hd
  rw [← mul_apply_left hd χ.LStar, d.denom_LStar χ, d.num_eq χ hd,
    χ.zetaExpr_eq_dual d.law p.toPoissonPair p.good_f p.good_g hs', p.zeta_dual hs']

omit d in
theorem completed_eq : χ.euler.completed = χ.euler.conductorFactor * χ.LStar :=
  mul_assoc _ _ _

theorem completed_FE :
    χ.euler.completed = const χ.rootNumber * χ⁻¹.euler.completed.reflect 1 := by
  have hc : χ⁻¹.euler.conductorFactor = χ.euler.conductorFactor := by
    simp [EulerData.conductorFactor, euler_conductor_inv]
  rw [completed_eq, d.LStar_FE χ, completed_eq, d.eps_eq χ, hc, map_mul]
  rw [← mul_assoc, mul_left_comm χ.euler.conductorFactor]
  simp [mul_assoc]

theorem hasFE (h : χ.IsUnitary) : χ.euler.HasFE χ.rootNumber := by
  rw [EulerData.hasFE_iff]
  refine (d.completed_FE χ).trans ?_
  rw [χ.euler_inv_of_isUnitary h, (d.continuation χ).completed_bar]
  congr 1
  ext; simp

omit d in
private theorem ord_completed (s : ℂ) : χ.euler.completed.ord s = χ.LStar.ord s := by
  rw [EulerData.ord_completed, LStar, ord_mul]

theorem ord_bound (s : ℂ) : -1 ≤ χ.euler.completed.ord s := by
  rw [ord_completed]
  have h := d.ord_nonneg χ s
  rw [ord_mul, ord_denom] at h
  split at h <;> omega

private theorem ord_negative_first {s : ℂ} (hs : χ.param = -s) :
    χ.euler.completed.ord s < 0 ↔ χ.IsNormPow := by
  have he : d.num χ s = d.f χ 0 * χ.poleCoeff d.c := by
    rw [num, denom_apply, hs, add_neg_cancel]
    ring
  have ho : χ.denom.ord s = 1 := by rw [ord_denom, ite_eq_left (.inl hs)]
  rw [ord_completed]
  have h := d.ord_nonneg χ s
  rw [show χ.LStar.ord s < 0 ↔ (χ.denom * χ.LStar).ord s = 0 by
        rw [ord_mul, ho] at h ⊢; omega,
    ord_eq_zero_iff, d.denom_LStar χ, he, poleCoeff]
  split
  next hn =>
    exact iff_of_true (mul_ne_zero ((d.pair χ).zero hn)
      (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr d.pos.ne'))) hn
  next hn => exact iff_of_false (by simp) hn

private theorem ord_negative_second {s : ℂ} (hs : χ.param = 1-s) :
    χ.euler.completed.ord s < 0 ↔ χ.IsNormPow := by
  rw [d.completed_FE χ, ord_mul, ord_const, zero_add, ord_reflect,
    d.ord_negative_first χ⁻¹ (by rw [param_inv, hs]), isNormPow_inv]

theorem ord_negative (s : ℂ) :
    χ.euler.completed.ord s < 0 ↔ χ = normPow F (-s) ∨ χ = normPow F (1-s) := by
  constructor
  · intro h
    by_cases h₁ : χ.param = -s
    · left; rw [← h₁]
      exact χ.isNormPow_iff.mp ((d.ord_negative_first χ h₁).mp h)
    by_cases h₂ : χ.param = 1-s
    · right; rw [← h₂]
      exact χ.isNormPow_iff.mp ((d.ord_negative_second χ h₂).mp h)
    have ho := d.ord_nonneg χ s
    rw [ord_mul, ord_denom, ite_eq_right (not_or.mpr ⟨h₁,h₂⟩), zero_add, ← ord_completed] at ho
    exact (h.not_ge ho).elim
  · rintro (rfl|rfl)
    · exact (d.ord_negative_first _ (param_normPow _)).mpr ⟨_,rfl⟩
    · exact (d.ord_negative_second _ (param_normPow _)).mpr ⟨_,rfl⟩

theorem ord_L_negative (s : ℂ) :
    χ.euler.L.ord s < 0 ↔ χ = normPow F (1-s) := by
  constructor
  · intro h
    rcases (d.ord_negative χ s).mp ((χ.euler.ord_completed_le s).trans_lt h) with h'|h'
    · have ho := d.ord_bound χ s
      rw [EulerData.ord_completed] at ho
      have ha : χ.euler.archFactor.ord s < 0 := h'.symm ▸ ord_archFactor_neg F s
      omega
    · exact h'
  · intro h
    have ha : χ.euler.archFactor.ord s = 0 :=
      (ord_eq_zero_iff _ _).mpr (χ.archFactor_ne_zero (by
        rw [h, exponent_normPow, Complex.sub_re, Complex.one_re]; linarith))
    have ho := (d.ord_negative χ s).mpr (.inr h)
    rwa [EulerData.ord_completed, ha, zero_add] at ho

theorem ord_L_bound (s : ℂ) : -1 ≤ χ.euler.L.ord s :=
  (d.ord_bound χ s).trans (χ.euler.ord_completed_le s)

end TateData
end OAI.NumberTheory.Langlands.HeckeChar
