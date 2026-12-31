module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Height
public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tail
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.PNT.Ideals
import OAI.NumberTheory.Langlands.BlochKatoPositiveCharacter
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.NumberTheory.Langlands.CoefficientComparison
import Mathlib.LinearAlgebra.Countable

/-!
# Applying the geometricity criterion
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open ArithmeticGeometry.Langlands GaloisReciprocity

open Filter Real

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
  {q : E →+* QpBar p} {f : AbsGal ℚ → QpBar p}

private def Low (q : E →+* QpBar p) (f : AbsGal ℚ → QpBar p) : Prop :=
  ∃ C b : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
    (∃ z : E, IsIntegral ℤ z ∧ f v.aFrob = q z) ∧
    weilHeight (f v.aFrob) ≤ C * log v.q ^ b

private theorem large (r : ℝ) : ∀ᶠ v : FinPlace ℚ in cofinite, r ≤ (v.q : ℝ) :=
  ((PNT.ideals ℚ).through r).finite_toSet.subset fun _ hv =>
    ((PNT.ideals ℚ).mem_through ..).mpr (le_of_not_ge hv)

private theorem log_large (r : ℝ) : ∀ᶠ v : FinPlace ℚ in cofinite, r ≤ log v.q :=
  (large (exp r)).mono fun v hv => (le_log_iff_exp_le ((PNT.ideals ℚ).pos v)).mpr hv

private theorem Low.geometric [PeriodRings] [Inverse.Height]
    (h : Low q f) (hf : FrobeniusFunction f) : (translateRep hf.finite).Geometric := by
  obtain ⟨C, b, h⟩ := h
  apply Inverse.Height.geometric hf
  · let j : E →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
    let := j.toRingHom.toAlgebra
    let := q.toAlgebra
    have : Algebra.IsAlgebraic E (AlgClosure ℚ) :=
      Algebra.IsAlgebraic.extendScalars (algebraMap ℚ E).injective
    let s : AlgClosure ℚ →ₐ[E] QpBar p := IsAlgClosed.lift
    refine ⟨s.toRingHom, j.fieldRange,
      j.equivFieldRange.toLinearEquiv.finiteDimensional, 1 + b, ?_⟩
    filter_upwards [h, log_large C] with v hv hC
    obtain ⟨⟨z, _, hz⟩, hv⟩ := hv
    refine ⟨⟨j z, ⟨z, rfl⟩, hz.trans (s.commutes z).symm⟩, hv.trans ?_⟩
    have hq : 0 < log v.q := log_pos ((PNT.ideals ℚ).one_lt v)
    rw [rpow_add hq, rpow_one]
    gcongr
  · filter_upwards [h] with v hv
    obtain ⟨z, hi, hz⟩ := hv.1
    rw [hz]
    exact hi.map q.toIntAlgHom

open _root_.NumberField WeilHeightFacts in
open scoped NNReal in
private theorem house_bound [WeilHeightFacts]
    (q : E →+* QpBar p) {z : E} (hi : IsIntegral ℤ z) {r : ℝ}
    (h : ∀ τ : E →+* ℂ, log (max 1 ‖τ z‖) ≤ r) :
    weilHeight (q z) ≤ r := by
  rw [weilHeight_map]
  refine (weilHeight_le_house hi).trans ?_
  obtain ⟨τ, -, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : E →+* ℂ => ‖i z‖₊)
  rw [house_eq_sup', eq]
  exact h τ

open FRep

private theorem trace_tiny {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal ℚ)}
    {w : ℤ} (h : X.HasWeight ι w) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      ‖ι (X.char v.aFrob)‖ ≤ X.dim * (v.q : ℝ) ^ (-(w : ℝ) / 2) := by
  filter_upwards [hasWeight_iff_arithmetic.mp h] with v hv
  rw [← X.sum_roots, map_multiset_sum]
  refine (norm_multiset_sum_le _).trans
    ((Multiset.sum_le_card_nsmul _ ((v.q : ℝ) ^ (-(w : ℝ) / 2)) ?_).trans ?_)
  · simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact (hv x hx).le
  · rw [Multiset.card_map, Multiset.card_map, card_roots, nsmul_eq_mul]

variable [PeriodRings] [GeoAPI] [GeoWeightPurity] [Inverse.Height] [WeightFiltrationTheory]

private theorem Low.echo (h : Low q f) (hf : FrobeniusFunction f) (ι : QpBar p ≃+* ℂ) :
    ∃ D : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
      log (max 1 ‖ι (f v.aFrob)‖) ≤ D * log v.q := by
  have hg := h.geometric hf
  obtain ⟨s, c, hc, eq⟩ := hg.separated.chars hf.central
  have geo i (hi : i ∈ s) : i.out.Geometric :=
    hg.of_subquotient ((mem_factors _ _).mp (hc i hi).1)
  choose! w hw using fun i hi => (geo i hi).simple_weight i.simple_out ι
  have bound := (eventually_all_finset s).mpr (fun i hi => trace_tiny (hw i hi))
  obtain ⟨r, hr⟩ := (s.finite_toSet.image (fun i => -(w i : ℝ) / 2)).bddAbove
  let K := ∑ i ∈ s, ‖ι (c i)‖ * i.out.dim
  refine ⟨1 + max 0 r, ?_⟩
  filter_upwards [bound, large K] with v hv hK
  have hq : 1 < (v.q : ℝ) := (PNT.ideals ℚ).one_lt v
  rw [mul_comm, log_le_iff_le_exp (by positivity), ← rpow_def_of_pos (by positivity)]
  refine max_le (one_le_rpow hq.le (by positivity)) ?_
  rw [rpow_add (by positivity), rpow_one, eq, map_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (by positivity))
  unfold K
  rw [Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i hi
  rw [map_mul, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (hv i hi).trans ?_
  gcongr
  · exact hq.le
  · exact le_max_of_le_right (hr ⟨i, hi, rfl⟩)

variable [WeilHeightFacts]

private theorem Low.tail (h : Low q f) (hf : FrobeniusFunction f) :
    ∃ D : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite, weilHeight (f v.aFrob) ≤ D * log v.q := by
  have harch (τ : E →+* ℂ) : ∃ D : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
      ∀ z, f v.aFrob = q z → log (max 1 ‖τ z‖) ≤ D * log v.q := by
    have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨ι, hι⟩ := exists_padic_complex_comparison q τ
    obtain ⟨D, hD⟩ := h.echo hf ι
    refine ⟨D, hD.mono fun v hv z hz => ?_⟩
    rw [← hι, ← hz]
    exact hv
  choose d hd using harch
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  obtain ⟨_, _, h⟩ := h
  refine ⟨D, ?_⟩
  filter_upwards [h, eventually_all.mpr hd] with v hv ha
  obtain ⟨z, hi, hz⟩ := hv.1
  rw [hz]
  refine house_bound q hi (fun τ => (ha τ z hz).trans ?_)
  exact mul_le_mul_of_nonneg_right (hD ⟨τ, rfl⟩) (log_nonneg ((PNT.ideals ℚ).one_lt v).le)

public theorem tail_aux : Tail := by
  intro p _ K _ _ σ hσ c hc E _ _ q C b h
  exact Low.tail (q := q) (f := fun g => σ (c g)) ⟨C, b, h⟩ (hc.map σ hσ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
