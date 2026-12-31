module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dirichlet
public import OAI.NumberTheory.Langlands.AddCharacter
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Torus mean bound by Dirichlet average

Given a family of characters on A, form their joint image T. If a compact subset K
maps onto T then T is compact. If the characters in the family are divisible then
integer multiplication is injective there. For series in the characters we can
thus bound one coefficient using the Dirichlet covering trick.
-/

noncomputable section

open MeasureTheory Topology
open scoped ENNReal Pointwise ComplexConjugate

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TorusMean

variable {A X : Type} [AddCommGroup A] [TopologicalSpace A]
    (χ : X → AddCharacter A)

def trace : A →+ X → Additive Circle where
  toFun t x := .ofMul (χ x t)
  map_zero' := by ext; simp
  map_add' := by intro _ _; ext; simp

abbrev T : Type := (trace χ).range

def q : A →+ T χ := (trace χ).rangeRestrict

lemma surj : Function.Surjective (q χ) := (trace χ).rangeRestrict_surjective

lemma cont : Continuous (q χ) :=
  Continuous.subtype_mk (continuous_pi fun x ↦ (χ x).continuous) _

def coord (x : X) (t : T χ) : ℂ := ((t.val x).toMul : Circle)

lemma coord_q (x : X) (z : A) : coord χ x (q χ z) = χ x z := rfl

lemma continuous (x : X) : Continuous (coord χ x) :=
  continuous_subtype_val.comp ((continuous_apply x).comp continuous_subtype_val)

lemma coord_add (x : X) (s t : T χ) :
    coord χ x (s+t) = coord χ x s * coord χ x t := rfl

lemma norm (x : X) (t : T χ) : ‖coord χ x t‖ = 1 := Circle.norm_coe _

lemma inj (hdiv : ∀ k : ℕ, 0 < k → ∀ x, ∃ y, ∀ z, χ x z = χ y (k • z))
    (k : ℕ) (hk : 0 < k) : Function.Injective (fun t : T χ ↦ k • t) := by
  intro s t h
  obtain ⟨s, rfl⟩ := surj χ s
  obtain ⟨t, rfl⟩ := surj χ t
  apply Subtype.ext
  funext x
  change χ x s = χ x t
  obtain ⟨y, hy⟩ := hdiv k hk x
  rw [hy, hy t]
  have he : q χ (k • s) = q χ (k • t) := by simpa using h
  exact congrArg (fun t ↦ (t.val y).toMul) he

local instance : SecondCountableTopology (Additive Circle) :=
  inferInstanceAs (SecondCountableTopology Circle)

local instance [Countable X] : SecondCountableTopology (T χ) := by
  have : SecondCountableTopology (X → Additive Circle) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance : MeasurableSpace (T χ) := borel _
local instance : BorelSpace (T χ) := ⟨rfl⟩

section

variable (ν : Measure (T χ)) [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν]

lemma integral_div [DecidableEq X] (hχ : Function.Injective χ) (x y : X) :
    (∫ t, coord χ x t / coord χ y t ∂ν) = if x = y then 1 else 0 := by
  have hn t : coord χ y t ≠ 0 := by rw [← norm_ne_zero_iff, norm]; exact one_ne_zero
  split
  · rename_i h; subst x; simp_rw [div_self (hn _)]; simp
  rename_i h
  obtain ⟨s, hs⟩ : ∃ s, coord χ x s ≠ coord χ y s := by
    by_contra! he
    exact h (hχ (AddCharacter.ext fun z ↦ Subtype.ext (he (q χ z))))
  let I := ∫ t, coord χ x t / coord χ y t ∂ν
  have he : coord χ x s / coord χ y s * I = 1 * I := by
    unfold I
    rw [← integral_const_mul, one_mul]
    conv_rhs => rw [← integral_add_left_eq_self _ s]
    simp_rw [coord_add, mul_div_mul_comm]
  exact not_ne_iff.mp fun hI ↦ hs ((div_eq_one_iff_eq (hn s)).mp (mul_right_cancel₀ hI he))

lemma sq_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : Y → ℂ} (hf : Measurable f) :
    ‖∫ y, f y ∂μ‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  calc
    _ ≤ (∫⁻ y, ‖f y‖ₑ ∂μ)^2 := pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) _
    _ ≤ ((∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹))^2 := by
      refine pow_le_pow_left' ?_ _
      simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq (g := fun _ ↦ 1) μ
        Real.HolderConjugate.two_two hf.enorm.aemeasurable aemeasurable_const
    _ = _ := by exact_mod_cast ENNReal.rpow_inv_natCast_pow (by decide : 2 ≠ 0) _

lemma coeff_le [DecidableEq X] {ι : Type} [Countable ι] (hχ : Function.Injective χ)
    (c : ι → ℂ) (hc : Summable (fun j ↦ ‖c j‖)) (x : ι → X) (y : X) :
    ‖∑' j, if x j = y then c j else 0‖ₑ ^ 2 ≤
      ∫⁻ t, ‖∑' j, c j * coord χ (x j) t‖ₑ ^ 2 ∂ν := by
  let F j t := c j * (coord χ (x j) t / coord χ y t)
  have hF j t : ‖F j t‖ = ‖c j‖ := by simp [F, norm]
  have hn t : coord χ y t ≠ 0 := by rw [← norm_ne_zero_iff, norm]; exact one_ne_zero
  have hm j : Continuous (F j) :=
    continuous_const.mul ((continuous χ _).div (continuous χ _) hn)
  have he : (∑' j, if x j = y then c j else 0) = ∫ t, ∑' j, F j t ∂ν := by
    rw [← integral_tsum_of_summable_integral_norm]
    · exact tsum_congr fun j ↦ by simp [F, integral_const_mul, integral_div χ ν hχ]
    · exact fun j ↦ .of_bound (hm j).aestronglyMeasurable _ (.of_forall fun t ↦ (hF j t).le)
    · simpa [hF]
  rw [he]
  refine (sq_integral ν (continuous_tsum hm hc (fun j t ↦ (hF j t).le)).measurable).trans_eq ?_
  refine lintegral_congr fun t ↦ ?_
  simp_rw [F, ← mul_div_assoc, tsum_div_const]
  rw [← ofReal_norm, norm_div, norm, div_one, ofReal_norm]

end

variable [IsTopologicalAddGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A]

/-- Dirichlet control of one Fourier coefficient. -/
public lemma coeff_le_sum [Countable X] [DecidableEq X] {K : Set A} {d : A →+ A} {N : ℕ}
    (μ : Measure A) [μ.IsAddLeftInvariant] [SFinite μ]
    (h : Dirichlet.Cover K d N) (hK : IsCompact K) (i : ℕ)
    (r : A →+ A) (hr : Continuous r)
    (hspan : ∀ t, ∃ z ∈ K, ∀ x, χ x (r z) = χ x t)
    (hχ : Function.Injective χ)
    (hdiv : ∀ k : ℕ, 0 < k → ∀ x, ∃ y, ∀ z, χ x z = χ y (k • z))
    (f : ℕ → A →+ A) (hf : ∀ k ∈ Finset.Icc 1 (N^i), Continuous (f k))
    (hm : ∀ k ∈ Finset.Icc 1 (N^i), ∀ z, k • f k z = r (d^[i] z))
    {ι : Type} [Countable ι] (c : ι → ℂ) (hc : Summable (fun j ↦ ‖c j‖)) (x : ι → X) (y : X) :
    μ K * ‖∑' j, if x j = y then c j else 0‖ₑ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (N^i), ∫⁻ z in K-K-K+K, ‖∑' j, c j * (χ (x j) (f k z) : ℂ)‖ₑ ^ 2 ∂μ := by
  have hs t : ∃ z ∈ K, q χ (r z) = t := by
    obtain ⟨a, rfl⟩ := surj χ t
    obtain ⟨z, hz, he⟩ := hspan a
    exact ⟨z, hz, Subtype.ext (funext he)⟩
  have : CompactSpace (T χ) := by
    refine ⟨?_⟩
    have he : q χ '' (r '' K) = Set.univ := Set.eq_univ_of_forall fun t ↦ by
      obtain ⟨z, hz, rfl⟩ := hs t; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← he]
    exact (hK.image hr).image (cont χ)
  let ν : Measure (T χ) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  refine (mul_le_mul_right (coeff_le χ ν hχ c hc x y) (μ K)).trans ?_
  have hF : Continuous (fun t ↦ ∑' j, c j * coord χ (x j) t) :=
    continuous_tsum (fun j ↦ continuous_const.mul (continuous χ _)) hc
      (fun j t ↦ by simp [norm])
  exact h.mul_lintegral_le μ ν hK i ((q χ).comp r) hs (inj χ hdiv)
    (fun k ↦ (q χ).comp (f k)) (fun k hk ↦ (cont χ).comp (hf k hk))
    (fun k hk z ↦ (map_nsmul (q χ) _ _).symm.trans (congrArg (q χ) (hm k hk z))) _
    (hF.measurable.enorm.pow_const 2)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TorusMean
