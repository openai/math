module

public import OAI.NumberTheory.Langlands.UnitBall
public import OAI.ArithmeticGeometry.Langlands.Adic.AdicRegular
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Realize a complete valuation ring as the unit ball of a complete field
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands

universe u

namespace unitBall

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma dvd_iff_norm_le {a b : unitBall K} : a ∣ b ↔ ‖b‖ ≤ ‖a‖ := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one c))
  · intro h
    by_cases ha : a = 0
    · subst a
      rw [norm_zero, norm_le_zero_iff] at h
      exact h.symm ▸ dvd_zero _
    refine ⟨⟨(b : K) / (a : K), ?_⟩, Subtype.ext ?_⟩
    · rw [mem_unitBall, norm_div]
      exact (div_le_one (norm_pos_iff.mpr ha)).mpr h
    · exact (mul_div_cancel₀ _ (show (a : K) ≠ 0 from fun e => ha (Subtype.ext e))).symm

lemma isAdic {π : unitBall K} (hπ : 0 < ‖π‖) (hπ' : ‖π‖ < 1) :
    IsAdic (Ideal.span {π}) := by
  have eq (n : ℕ) :
      (↑(Ideal.span {π} ^ n) : Set (unitBall K)) = Metric.closedBall 0 (‖π‖ ^ n) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, Ideal.span_singleton_pow,
      SetLike.mem_coe, Ideal.mem_span_singleton, dvd_iff_norm_le, norm_pow]
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [eq n]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_pos hπ _).ne'
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ'
    exact ⟨n, by rw [eq n]; exact (Metric.closedBall_subset_ball hn).trans h⟩

lemma completeSpace_iff : CompleteSpace K ↔ CompleteSpace (unitBall K) := by
  have : (unitBall K : Set K) = Metric.closedBall 0 1 := by
    ext; rw [Metric.mem_closedBall, dist_zero_right]; rfl
  rw [NormedField.completeSpace_iff_isComplete_closedBall, ← this]
  exact completeSpace_coe_iff_isComplete.symm

end unitBall

namespace ValuationFraction

open ArithmeticGeometry.Langlands

open scoped NNReal

private def abs {K : Type u} [Field K] (w : Valuation K ℝ≥0) :
    AbsoluteValue K ℝ where
  toFun x := w x
  map_mul' x y := by rw [map_mul, NNReal.coe_mul]
  nonneg' x := (w x).coe_nonneg
  eq_zero' x := by rw [NNReal.coe_eq_zero, map_eq_zero]
  add_le' x y := by
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    exact (w.map_add _ _).trans (max_le le_self_add le_add_self)

variable {R : Type u} [CommRing R]

/-- A complete normed field realizing the valuation. -/
structure Model (v : Valuation R ℝ≥0) where
  Carrier : Type u
  [field : NormedField Carrier]
  [ultra : IsUltrametricDist Carrier]
  [complete : CompleteSpace Carrier]
  equiv : R ≃+* unitBall Carrier
  norm_eq (x) : ‖equiv x‖ = v x

private lemma model_of_fraction (v : Valuation R ℝ≥0) (hv : ∀ x y, x ∣ y ↔ v y ≤ v x)
    (π : R) [IsPrecomplete (Ideal.span {π}) R] (hπ : 0 < v π) (hπ' : v π < 1)
    (K : Type u) [NormedField K] [IsUltrametricDist K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ x, ‖algebraMap R K x‖ = v x) : Nonempty (Model v) := by
  let f : R →+* unitBall K := (algebraMap R K).codRestrict _ fun x => by
    rw [mem_unitBall, h, ← NNReal.coe_one, NNReal.coe_le_coe, ← map_one v, ← hv]
    exact one_dvd _
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj (nonZeroDivisors R) (x : K)
    change (x : K) * algebraMap R K b = algebraMap R K a at eq
    have : ↑b ∣ a := by
      rw [hv, ← NNReal.coe_le_coe, ← h, ← h, ← eq, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) x.prop
    obtain ⟨c, rfl⟩ := this
    rw [map_mul, mul_comm _ (algebraMap _ _ c)] at eq
    exact ⟨c, Subtype.ext (mul_right_cancel₀ (IsLocalization.map_units K b).ne_zero eq.symm)⟩
  have hnorm : ‖f π‖ = v π := h π
  have : CompleteSpace K := by
    have hadic := unitBall.isAdic (π := f π)
      (hnorm.symm ▸ (by exact_mod_cast hπ)) (hnorm.symm ▸ (by exact_mod_cast hπ'))
    rw [unitBall.completeSpace_iff, ← hadic.isPrecomplete_iff]
    simpa only [Ideal.map_span, Set.image_singleton] using Adic.isPrecomplete_map (Ideal.span {π}) f hf
  exact ⟨{ Carrier := K
           equiv := RingEquiv.ofBijective f
             ⟨fun _ _ e => IsFractionRing.injective R K (congrArg Subtype.val e), hf⟩
           norm_eq := h }⟩

theorem exists_model (v : Valuation R ℝ≥0) (hv : ∀ x y, x ∣ y ↔ v y ≤ v x)
    (π : R) [IsPrecomplete (Ideal.span {π}) R] (hπ : 0 < v π) (hπ' : v π < 1) :
    Nonempty (Model v) := by
  have : Nontrivial R := ⟨π, 0, fun e => hπ.ne' (e.symm ▸ map_zero _)⟩
  have eq (x) : v x = 0 ↔ x = 0 := by
    symm
    rw [← zero_dvd_iff, hv, map_zero, nonpos_iff_eq_zero]
  have : NoZeroDivisors R := ⟨fun {x y} => by rw [← eq, map_mul, mul_eq_zero, eq, eq]; exact id⟩
  have := NoZeroDivisors.to_isDomain R
  have hs : nonZeroDivisors R ≤ v.supp.primeCompl :=
    fun x hx e => nonZeroDivisors.ne_zero hx ((eq x).mp e)
  let w := v.extendToLocalization hs (FractionRing R)
  let : NormedField (FractionRing R) := (abs w).toNormedField
  have : IsUltrametricDist (FractionRing R) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm fun x y => w.map_add x y
  apply model_of_fraction v hv π hπ hπ' (FractionRing R)
  exact fun x => congrArg NNReal.toReal (v.extendToLocalization_apply_map_apply hs _ x)

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Construct a valuation by transferring the divisibility poset. -/
theorem exists_valuation (t : unitBall K →*₀ R)
    (ht : ∀ a b, t a ∣ t b ↔ ‖b‖ ≤ ‖a‖)
    (hs : ∀ x, ∃ a, Associated (t a) x) :
    ∃ v : Valuation R ℝ≥0, (∀ x y, x ∣ y ↔ v y ≤ v x) ∧
      ∀ a x, Associated (t a) x → (v x : ℝ) = ‖a‖ := by
  choose f hf using hs
  let v (x) := ‖f x‖₊
  have hv (x y) : x ∣ y ↔ v y ≤ v x := by
    rw [← (hf x).dvd_iff_dvd_left, ← (hf y).dvd_iff_dvd_right, ht]; rfl
  have eq (a x) (h : Associated (t a) x) : v x = ‖a‖₊ := by
    apply le_antisymm
    · exact (ht a (f x)).mp (h.trans (hf x).symm).dvd
    · exact (ht (f x) a).mp ((hf x).trans h.symm).dvd
  have add (x y) : v (x+y) ≤ max (v x) (v y) := by
    rcases le_total (v x) (v y) with h | h
    · rw [max_eq_right h, ← hv]; exact dvd_add ((hv _ _).mpr h) dvd_rfl
    · rw [max_eq_left h, ← hv]; exact dvd_add dvd_rfl ((hv _ _).mpr h)
  let w : Valuation R ℝ≥0 := {
    toFun := v
    map_zero' := by rw [eq 0 0, nnnorm_zero]; rw [map_zero]
    map_one' := by rw [eq 1 1, nnnorm_one]; rw [map_one]
    map_mul' := fun x y => by
      rw [eq (f x * f y), nnnorm_mul]
      rw [map_mul]
      exact (hf x).mul_mul (hf y)
    map_add_le_max' := add }
  exact ⟨w, hv, fun a x h => congrArg NNReal.toReal (eq a x h)⟩

/-- Reflection of divisibility from regularity and reflection of units. -/
lemma dvd_iff (t : unitBall K →*₀ R) (hr : ∀ b, b ≠ 0 → IsRegular (t b))
    (hu : ∀ b, IsUnit (t b) → ‖b‖ = 1)
    (a b) : t a ∣ t b ↔ ‖b‖ ≤ ‖a‖ := by
  refine ⟨fun h => ?_, fun h => map_dvd t (unitBall.dvd_iff_norm_le.mpr h)⟩
  by_contra! he
  have hb := norm_pos_iff.mp ((norm_nonneg _).trans_lt he)
  obtain ⟨c, rfl⟩ := unitBall.dvd_iff_norm_le.mpr he.le
  obtain ⟨x, hx⟩ := h
  rw [map_mul, mul_assoc] at hx
  have e : 1 = t c * x := (hr b hb).left ((mul_one _).trans hx)
  have hcu := hu c (isUnit_iff_dvd_one.mpr ⟨x,e⟩)
  rw [norm_mul, hcu, mul_one] at he
  exact (lt_irrefl _ he)

end ValuationFraction
end OAI.NumberTheory.Langlands
