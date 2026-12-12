module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space

import Mathlib.RingTheory.Localization.Integral
import OAI.NumberTheory.Transcendence.Deep.Gauss.AlgRel

/-!
# Series of bounded global denominator

* Subring properties.
* `Base.hasDenom`: the cusp expansion on the base line is of bounded
  denominator thanks to the shape condition.
* Consequently changes of frame and multiplication matrices on the cover
  preserve section-wise bounded denominator.
-/

@[expose] public section
noncomputable section

open scoped LaurentSeries PowerSeries Polynomial

namespace LaurentSeries

namespace HasDenom
variable {K L : Type} [Field K] [Field L] {x y : K⸨X⸩}

lemma of_integral (h : ∀ i, IsIntegral ℤ (x.coeff i)) : HasDenom x :=
  ⟨1, one_ne_zero, by simpa⟩

lemma zero : HasDenom (0 : K⸨X⸩) :=
  of_integral (by simp [isIntegral_zero])

lemma one : HasDenom (1 : K⸨X⸩) :=
  of_integral fun i => by
    rw [HahnSeries.coeff_one]; split
    · exact isIntegral_one
    · exact isIntegral_zero

-- As for power series in MumfordTate.M.CuspSeries.
lemma add (hx : HasDenom x) (hy : HasDenom y) : HasDenom (x+y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, g⟩ := hy
  refine ⟨a*b, mul_ne_zero ha hb, fun i => ?_⟩
  rw [Nat.cast_mul, HahnSeries.coeff_add, mul_add, mul_assoc, mul_assoc, mul_left_comm (a : K)]
  exact ((isIntegral_natCast b).mul (h i)).add ((isIntegral_natCast a).mul (g i))

lemma neg (hx : HasDenom x) : HasDenom (-x) := by
  obtain ⟨d, hd, h⟩ := hx
  exact ⟨d, hd, fun i => by rw [HahnSeries.coeff_neg, mul_neg]; exact (h i).neg⟩

lemma mul (hx : HasDenom x) (hy : HasDenom y) : HasDenom (x*y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, g⟩ := hy
  refine ⟨a*b, mul_ne_zero ha hb, fun i => ?_⟩
  rw [Nat.cast_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  apply IsIntegral.sum
  intro kl _
  rw [mul_mul_mul_comm]
  exact (h kl.1).mul (g kl.2)

variable (K) in
def ring : Subring K⸨X⸩ where
  carrier := {x | HasDenom x}
  zero_mem' := zero
  add_mem' := add
  one_mem' := one
  mul_mem' := mul
  neg_mem' := neg

lemma sub (hx : HasDenom x) (hy : HasDenom y) : HasDenom (x-y) :=
  (ring K).sub_mem hx hy

lemma pow (hx : HasDenom x) (n : ℕ) : HasDenom (x^n) :=
  (ring K).pow_mem hx n

variable {ι : Type*} {s : Finset ι} {f : ι → K⸨X⸩}

lemma sum (h : ∀ i ∈ s, HasDenom (f i)) : HasDenom (∑ i ∈ s, f i) :=
  (ring K).sum_mem h

lemma prod (h : ∀ i ∈ s, HasDenom (f i)) : HasDenom (∏ i ∈ s, f i) :=
  (ring K).prod_mem h

lemma common [Finite ι] (h : ∀ i, HasDenom (f i)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i n, IsIntegral ℤ ((d : K) * (f i).coeff n) := by
  choose d hn hd using h
  cases nonempty_fintype ι
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr fun i _ => hn i, fun i n => ?_⟩
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hb, mul_comm (d i), Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast b).mul (hd i n)

lemma expand_iff (e : ℕ+) : HasDenom (expand e x) ↔ HasDenom x := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun i => by rw [← coeff_expand_mul e]; apply h⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, fun i => ?_⟩
    rw [coeff_expand]
    split
    · apply h
    · rw [mul_zero]; exact isIntegral_zero

lemma expand (h : HasDenom x) (e : ℕ+) : HasDenom (expand e x) :=
  (expand_iff e).mpr h

lemma mapHom_iff (σ : K →+* L) :
    HasDenom (mapHom σ x) ↔ HasDenom x := by
  unfold HasDenom
  simp only [coeff_mapHom, ← map_natCast σ, ← map_mul]
  have hh (a : K) : IsIntegral ℤ (σ a) ↔ IsIntegral ℤ a :=
    isIntegral_algHom_iff σ.toIntAlgHom σ.injective
  simp only [hh]

lemma mapHom (h : HasDenom x) (σ : K →+* L) :
    HasDenom (mapHom σ x) := (mapHom_iff σ).mpr h

lemma single_algebraic (i : ℤ) {a : K} (ha : IsAlgebraic ℤ a) :
    HasDenom (HahnSeries.single i a) := by
  obtain ⟨d, r, hd, hr⟩ := ha.exists_nsmul_eq (integralClosure ℤ K)
  refine ⟨d, hd, fun j => ?_⟩
  rw [HahnSeries.coeff_single]; split
  · rw [← nsmul_eq_mul, hr]
    exact r.property
  · rw [mul_zero]; exact isIntegral_zero

/-! ### Rescaling -/

lemma rescale (h : HasDenom x) (u : Kˣ) (hu : IsIntegral ℤ (u:K)) :
    HasDenom (rescale u x) := by
  -- first, series with no negative coefficients
  have h0 (y : K⸨X⸩) (ho : y.HasOrder 0) (hy : HasDenom y) :
      HasDenom (LaurentSeries.rescale u y) := by
    obtain ⟨d, hd, hi⟩ := hy
    refine ⟨d, hd, fun i => ?_⟩
    rw [coeff_rescale]
    by_cases hn : i < 0
    · rw [ho.coeff_eq_zero hn, mul_zero, mul_zero]
      exact isIntegral_zero
    · lift i to ℕ using le_of_not_gt hn
      rw [zpow_natCast, Units.val_pow_eq_pow_val, mul_left_comm]
      exact (hu.pow i).mul (hi _)

  let m := x.order
  have hm : HasOrder (HahnSeries.single (-m) (1:K) * x) 0 := by
    simpa [m] using (hasOrder_single (-m) 1).mul (hasOrder_order x)
  have hm' := h0 _ hm ((single_algebraic _ isIntegral_one.isAlgebraic).mul h)
  have he : HahnSeries.single m (1:K) * (HahnSeries.single (-m) (1:K) * x) = x := by
    rw [← mul_assoc, HahnSeries.single_mul_single]
    simp
  rw [← he, map_mul, rescale_single]
  apply mul _ hm'
  rw [mul_one]
  apply single_algebraic
  cases m with
  | ofNat n =>
    simpa using (hu.pow n).isAlgebraic
  | negSucc n =>
    simpa using (hu.pow (n+1)).isAlgebraic.inv

lemma coe_iff (g : K⟦X⟧) :
    HasDenom (g : K⸨X⸩) ↔
      ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d : K) * PowerSeries.coeff i g) := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun i => by simpa using h i⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, fun i => ?_⟩
    by_cases hi : i < 0
    · rw [(hasOrder_coe g).coeff_eq_zero hi, mul_zero]; exact isIntegral_zero
    lift i to ℕ using le_of_not_gt hi
    simpa using h i

/-! ### Algebraic numbers -/

variable [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]

lemma single (i : ℤ) (a : K) : HasDenom (HahnSeries.single i a) :=
  single_algebraic i ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic a))

lemma C (a : K) : HasDenom (HahnSeries.C a) :=
  single 0 a

variable (K) in
def algebra : Subalgebra K K⸨X⸩ where
  __ := ring K
  algebraMap_mem' := C

lemma polynomial (p : K[X]) : HasDenom (algebraMap K[X] K⸨X⸩ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.algebraMap_hahnSeries_apply,
      Polynomial.coe_C, Polynomial.coe_X, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X]
    exact (C a).mul ((single 1 1).pow n)

end HasDenom
end LaurentSeries

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open LaurentSeries Curves

lemma psDenom_iff_hasDenom {s : ℚ⟦X⟧} : PSDenom s ↔ HasDenom (s : ℚ⸨X⸩) :=
  (HasDenom.coe_iff s).symm

lemma PSDenom.hasDenom {s : ℚ⟦X⟧} (h : PSDenom s) : HasDenom (s : ℚ⸨X⸩) :=
  psDenom_iff_hasDenom.mp h

lemma psDenom_regularPart {x : ℚ⸨X⸩} (h : HasDenom x) : PSDenom x.regularPart := by
  obtain ⟨d, hd, hi⟩ := h
  exact ⟨d, hd, fun i => by rw [coeff_regularPart]; exact hi _⟩

/-! ## Cusp -/

namespace Base
variable (B : Base)

/-- Denominator polynomial lifts to a unit of integral Laurent series. -/
lemma exists_d_unit : ∃ u : (ℤ⸨X⸩)ˣ,
    mapHom (algebraMap ℤ ℚ) u = algebraMap ℚ[X] ℚ⸨X⸩ B.line.d := by
  obtain ⟨Q, hQ, hd⟩ := B.shape
  have hu : IsUnit (Q : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
    exact isUnit_one
  have hu' := (isUnit_single_one 1).mul (hu.map (HahnSeries.ofPowerSeries ℤ ℤ))
  refine ⟨hu'.unit, ?_⟩
  rw [IsUnit.unit_spec, map_mul, mapHom_single, map_one, mapHom_coe, hd, map_mul,
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X, Polynomial.algebraMap_hahnSeries_apply]
  have he : PowerSeries.map (algebraMap ℤ ℚ) Q = ↑(Q.map (algebraMap ℤ ℚ)) := by
    ext
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_map]
  rw [he]

lemma hasDenom (x : B.line.R) : HasDenom (algebraMap B.line.R ℚ⸨X⸩ x) := by
  obtain ⟨n, p, h⟩ := IsLocalization.Away.surj B.line.d x
  apply_fun algebraMap B.line.R ℚ⸨X⸩ at h
  obtain ⟨u, hu⟩ := B.exists_d_unit
  rw [map_mul, map_pow, Line.cusp_poly, Line.cusp_poly, ← hu] at h
  let v := mapHom (algebraMap ℤ ℚ) u⁻¹.val
  have hv : mapHom (algebraMap ℤ ℚ) u * v = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  apply_fun (· * v ^ n) at h
  rw [mul_assoc, ← mul_pow, hv, one_pow, mul_one] at h
  have hv' : HasDenom v := HasDenom.of_integral fun i => by
    rw [coeff_mapHom]
    exact isIntegral_algebraMap
  rw [h]
  exact (HasDenom.polynomial p).mul (hv'.pow n)

noncomputable def denomAlgebra : Subalgebra B.line.R ℚ⸨X⸩ where
  __ := HasDenom.ring ℚ
  algebraMap_mem' := B.hasDenom

end Base

open Module

namespace Base
variable (B : Base) {A : Cover B.line}
  {ι ι' : Type*} [Fintype ι] {s : A.Cusp}

/-- Denominator-boundedness transfers across bases. -/
lemma hasDenom_coord (b : Basis ι B.line.R A) (hs : ∀ i, HasDenom (s.coord b i))
    (b' : Basis ι' B.line.R A) (i) : HasDenom (s.coord b' i) := by
  let D := AlgRel.diagonal B.denomAlgebra
  have h : (D.tensor A).rel s s := (D.tensor_iff b).mpr fun k => ⟨hs k, rfl⟩
  exact (D.repr b' h i).1

/-- Likewise for multiplication matrices in any basis. -/
lemma hasDenom_mulMat (b : Basis ι B.line.R A) (hs : ∀ i, HasDenom (s.coord b i))
    [Fintype ι'] [DecidableEq ι'] (b' : Basis ι' B.line.R A) (i j) :
    HasDenom (Cover.Cusp.mulMat b' s i j) := by
  let D := AlgRel.diagonal B.denomAlgebra
  have h : (D.tensor A).rel s s := (D.tensor_iff b).mpr fun k => ⟨hs k, rfl⟩
  exact (D.leftMulMatrix b' h i j).1

end Base

end OAI.NumberTheory.Transcendence.MumfordTate.L
