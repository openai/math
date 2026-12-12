module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Minpoly
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Polynomials, coefficient vectors and naive heights

Support for approximation in fixed degree, including finite sets of bounded
height, and a height bound at a root via Mahler measure.
-/

@[expose] public section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

/-! ## Coefficient vectors -/

abbrev Vec (d : ℕ) (R : Type*) := Fin (d+1) → R

variable {d : ℕ}

section
variable {R S : Type*} [Semiring R] [Semiring S]

open scoped Classical in
/-- `ofFn (d+1)`, hiding the `DecidableEq` instance. -/
def ofVec : Vec d R →ₗ[R] R[X] := ofFn (d+1)

open scoped Classical

lemma ofVec_injective (d : ℕ) : Function.Injective (ofVec (d := d) (R := R)) :=
  injective_ofFn _

lemma ofVec_eq_zero {v : Vec d R} : ofVec v = 0 ↔ v = 0 :=
  map_eq_zero_iff _ (ofVec_injective d)

lemma natDegree_ofVec_le (v : Vec d R) : (ofVec v).natDegree ≤ d :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v)

lemma toFn_apply (f : R[X]) {n : ℕ} (i : Fin n) : toFn n f i = f.coeff i := rfl

@[simp] lemma toFn_ofVec (v : Vec d R) : toFn (d+1) (ofVec v) = v :=
  toFn_comp_ofFn_eq_id _ v

lemma ofVec_toFn {f : R[X]} (hf : f.natDegree ≤ d) : ofVec (toFn (d+1) f) = f :=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hf)

@[simp] lemma coeff_ofVec (v : Vec d R) (i : Fin (d+1)) :
    (ofVec v).coeff i = v i := congrFun (toFn_ofVec v) i

lemma ofVec_sum (v : Vec d R) : ofVec v = ∑ i, monomial i.val (v i) :=
  ofFn_eq_sum_monomial v

lemma map_ofVec (v : Vec d R) (f : R →+* S) :
    (ofVec v).map f = ofVec (fun i ↦ f (v i)) := by
  simp [ofVec_sum, Polynomial.map_sum]

lemma toFn_map (f : R[X]) (g : R →+* S) (n : ℕ) :
    toFn n (f.map g) = fun i ↦ g (toFn n f i) := by
  ext i
  exact coeff_map _ _

end

lemma aeval_ofVec {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (x : S) (v : Vec d R) :
    aeval x (ofVec v) = ∑ i, algebraMap R S (v i) * x ^ i.val := by
  simp [ofVec_sum]

/-! ## supNorm -/

section
variable {R : Type*} [NormedRing R]

lemma supNorm_le_iff {f : R[X]} {C : ℝ} : f.supNorm ≤ C ↔ ∀ i, ‖f.coeff i‖ ≤ C := by
  refine ⟨fun h i ↦ (f.le_supNorm i).trans h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := f.exists_eq_supNorm
  exact hi.trans_le (h i)

lemma supNorm_pos {f : R[X]} (hf : f ≠ 0) : 0 < f.supNorm :=
  f.supNorm_nonneg.lt_of_ne' (mt f.supNorm_eq_zero_iff.mp hf)

lemma supNorm_add_le (f g : R[X]) : (f+g).supNorm ≤ f.supNorm + g.supNorm := by
  refine supNorm_le_iff.mpr fun i ↦ ?_
  rw [coeff_add]
  exact (norm_add_le ..).trans (add_le_add (f.le_supNorm i) (g.le_supNorm i))

lemma supNorm_smul [NormMulClass R] (a : R) (f : R[X]) :
    (a • f).supNorm = ‖a‖ * f.supNorm := by
  refine le_antisymm (supNorm_le_iff.mpr fun i ↦ ?_) ?_
  · rw [coeff_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (f.le_supNorm i) (norm_nonneg _)
  · obtain ⟨i, hi⟩ := f.exists_eq_supNorm
    rw [hi, ← norm_mul, ← smul_eq_mul, ← coeff_smul]
    exact le_supNorm _ _

lemma supNorm_map {S : Type*} [NormedRing S] (f : R[X]) (g : R →+* S)
    (hg : ∀ x, ‖g x‖ = ‖x‖) : (f.map g).supNorm = f.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, hg]

lemma supNorm_map_int [NormSMulClass ℤ R] [NormOneClass R] (f : ℤ[X]) :
    (f.map (algebraMap ℤ R)).supNorm = f.supNorm := by
  refine supNorm_map _ _ fun x ↦ ?_
  change ‖(x : R)‖ = _
  rw [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one, Int.cast_abs, Int.norm_eq_abs]

lemma norm_toFn_le (f : R[X]) (n : ℕ) : ‖toFn n f‖ ≤ f.supNorm :=
  (pi_norm_le_iff_of_nonneg f.supNorm_nonneg).mpr fun i ↦ f.le_supNorm i

lemma norm_toFn {f : R[X]} (hf : f.natDegree ≤ d) :
    ‖toFn (d+1) f‖ = f.supNorm := by
  refine (norm_toFn_le ..).antisymm (supNorm_le_iff.mpr fun i ↦ ?_)
  by_cases hi : i < d+1
  · exact norm_le_pi_norm (toFn (d+1) f) ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega), norm_zero]
    exact norm_nonneg _

@[simp] lemma supNorm_ofVec (v : Vec d R) : (ofVec v).supNorm = ‖v‖ := by
  rw [← norm_toFn (natDegree_ofVec_le v), toFn_ofVec]

end

lemma one_le_supNorm {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ f.supNorm := by
  refine le_trans ?_ (f.le_supNorm f.natDegree)
  change _ ≤ ‖f.leadingCoeff‖
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

lemma finite_supNorm_le (d : ℕ) (H : ℝ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ f.supNorm ≤ H}.Finite :=
  (((isCompact_closedBall (0 : Vec d ℤ) H).finite_of_discrete).image ofVec).subset <| by
    rintro f ⟨hd, hH⟩
    exact ⟨toFn _ f, by simpa [Metric.mem_closedBall, norm_toFn hd], ofVec_toFn hd⟩

/-! ### Height bounds for divisors -/

def heightFactor (d : ℕ) : ℝ := 2 ^ d * (d+1 : ℝ)

lemma heightFactor_pos (d : ℕ) : 0 < heightFactor d := by
  unfold heightFactor
  positivity

lemma supNorm_le_of_dvd {f g : ℤ[X]} (hfg : f ∣ g) (hg : g ≠ 0) (hd : g.natDegree ≤ d) :
    f.supNorm ≤ heightFactor d * g.supNorm := by
  let α := algebraMap ℤ ℂ
  have hm : (f.map α).mahlerMeasure ≤ (g.map α).mahlerMeasure := by
    obtain ⟨q, rfl⟩ := hfg
    rw [Polynomial.map_mul, mahlerMeasure_mul]
    refine le_mul_of_one_le_right (mahlerMeasure_nonneg _) ?_
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective (show Function.Injective α from Int.cast_injective)]
    change (1 : ℝ) ≤ ‖(q.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hg))
  rw [← supNorm_map_int (R := ℂ) f, ← supNorm_map_int (R := ℂ) g, heightFactor, mul_assoc]
  refine (supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure _).trans
    (mul_le_mul ?_ (hm.trans ?_) (mahlerMeasure_nonneg _) (by positivity))
  · have hfd : (f.map α).natDegree ≤ d :=
      natDegree_map_le.trans ((natDegree_le_of_dvd hfg hg).trans hd)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hfd)
  · refine (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (supNorm_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    exact (add_le_add_left (Nat.cast_le.mpr (natDegree_map_le.trans hd)) 1).trans
      (le_self_pow₀ (by simp) (by decide))

/-! ## primitiveMinpoly -/

variable {K : Type*} [Field K] [CharZero K] {x : K}

lemma primitiveMinpoly_ne_zero (hx : IsAlgebraic ℚ x) : primitiveMinpoly x ≠ 0 :=
  (primitiveMinpoly_spec hx).primitive.ne_zero

lemma one_le_naiveHeight (hx : IsAlgebraic ℚ x) : 1 ≤ naiveHeight x :=
  one_le_supNorm (primitiveMinpoly_ne_zero hx)

lemma aeval_primitiveMinpoly (hx : IsAlgebraic ℚ x) : aeval x (primitiveMinpoly x) = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  exact minpoly.dvd_iff.mp (primitiveMinpoly_spec hx).assoc.symm.dvd

lemma primitiveMinpoly_natDegree (hx : IsAlgebraic ℚ x) :
    (primitiveMinpoly x).natDegree = (minpoly ℚ x).natDegree := by
  have h := (primitiveMinpoly_spec hx).assoc
  have h0 := minpoly.ne_zero hx.isIntegral
  rw [← natDegree_map_eq_of_injective
    (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)]
  exact (natDegree_le_of_dvd h.dvd h0).antisymm
    (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr h0))

lemma primitiveMinpoly_dvd (hx : IsAlgebraic ℚ x) {f : ℤ[X]} (h : aeval x f = 0) :
    primitiveMinpoly x ∣ f := by
  rw [← aeval_map_algebraMap ℚ] at h
  have hp := primitiveMinpoly_spec hx
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp.primitive).mpr
  exact hp.assoc.dvd.trans (minpoly.dvd ℚ x h)

lemma primitiveMinpoly_integral (hx : IsIntegral ℤ x) :
    primitiveMinpoly x = minpoly ℤ x := by
  apply (primitiveMinpoly_spec (hx.tower_top (A := ℚ)).isAlgebraic).unique
  exact ⟨(minpoly.monic hx).isPrimitive, by rw [(minpoly.monic hx).leadingCoeff]; decide,
    by rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]⟩

lemma primitiveMinpoly_monic (hx : IsIntegral ℤ x) : (primitiveMinpoly x).Monic := by
  rw [primitiveMinpoly_integral hx]
  exact minpoly.monic hx

lemma map_primitiveMinpoly_integral (hx : IsIntegral ℤ x) :
    (primitiveMinpoly x).map (algebraMap ℤ ℚ) = minpoly ℚ x := by
  rw [primitiveMinpoly_integral hx, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]

lemma intMap_injective : Function.Injective (algebraMap ℤ K) := Int.cast_injective

lemma map_int_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : f.map (algebraMap ℤ K) ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_map_of_injective intMap_injective,
    map_ne_zero_iff _ intMap_injective]
  exact leadingCoeff_ne_zero.mpr hf

lemma natDegree_map_int (f : ℤ[X]) :
    (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective intMap_injective _

lemma isAlgebraic_of_aeval_eq_zero {f : ℤ[X]} (hf : f ≠ 0) (h : aeval x f = 0) :
    IsAlgebraic ℚ x :=
  ⟨f.map (algebraMap ℤ ℚ), map_int_ne_zero hf, by rw [aeval_map_algebraMap]; exact h⟩

/-- Degree and height control even in case of a reducible polynomial. -/
lemma bounds_of_root {f : ℤ[X]} (hf : f ≠ 0) (h : aeval x f = 0) (hd : f.natDegree ≤ d) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d ∧
      naiveHeight x ≤ heightFactor d * f.supNorm := by
  have hx := isAlgebraic_of_aeval_eq_zero hf h
  have hdvd := primitiveMinpoly_dvd hx h
  rw [← primitiveMinpoly_natDegree hx]
  exact ⟨hx, (natDegree_le_of_dvd hdvd hf).trans hd, supNorm_le_of_dvd hdvd hf hd⟩

lemma associated_minpoly_of_root {f : ℤ[X]} (h : aeval x f = 0)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ))) :
    Associated (f.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
  rw [← aeval_map_algebraMap ℚ] at h
  have hx : IsAlgebraic ℚ x := ⟨_, hi.ne_zero, h⟩
  have hdvd := minpoly.dvd ℚ x h
  exact associated_of_dvd_dvd ((minpoly.irreducible hx.isIntegral).dvd_symm hi hdvd) hdvd

lemma primitiveMinpoly_eq_of_root {f : ℤ[X]} (h : aeval x f = 0)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hp : f.IsPrimitive) (hl : 0 < f.leadingCoeff) :
    primitiveMinpoly x = f :=
  (primitiveMinpoly_spec (isAlgebraic_of_aeval_eq_zero hp.ne_zero h)).unique
    ⟨hp, hl, associated_minpoly_of_root h hi⟩

theorem finite_naiveHeight_le (d : ℕ) (H : ℝ) :
    {x : K | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ naiveHeight x ≤ H}.Finite :=
  ((finite_supNorm_le d H).biUnion (fun f _ ↦ (f.rootSet K).toFinite)).subset <| by
    rintro x ⟨hx, hd, hH⟩
    rw [← primitiveMinpoly_natDegree hx] at hd
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨hd, hH⟩, (mem_rootSet_of_ne (primitiveMinpoly_ne_zero hx)).mpr
      (aeval_primitiveMinpoly hx)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
