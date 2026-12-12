module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.LaurentSeries

/-!
# Frobenius pole slope algebra

Paper 1 §F.5. Functions on the punctured line satisfying the slope bound are
represented by their Laurent expansions at the cusp. We allow a finite pole
there. The polynomial parameter `D` represents the **other** finite punctures
(so it should not vanish at the cusp in applications). `Slope D` means,
roughly, to precision `p^j` a function becomes a Laurent polynomial of highest
degree `≤ (d+1)*n` after multiplication by `D^n`, where `n=2*p*j + O(1)` and
`d = D.natDegree`.

Closure under products uses the ultrametric digit trick (implemented as
peeling one digit off one factor and decreasing precision in the recursive
call). Naively multiplying approximants would double the slope each time.
-/

@[expose] public section
noncomputable section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace LaurentSeries

section Norm

/-- Coefficientwise Gauss bound. -/
def GaussLE {R : Type*} [SeminormedAddCommGroup R] (x : R⸨X⸩) (M : ℝ) : Prop :=
  ∀ i : ℤ, ‖x.coeff i‖ ≤ M

variable {R : Type*} [SeminormedAddCommGroup R] {x y : R⸨X⸩} {M N : ℝ}

namespace GaussLE

lemma mono (hx : GaussLE x M) (h : M ≤ N) : GaussLE x N :=
  fun i => (hx i).trans h

lemma nonneg (hx : GaussLE x M) : 0 ≤ M :=
  (norm_nonneg _).trans (hx 0)

lemma neg (hx : GaussLE x M) : GaussLE (-x) M := by
  intro i
  rw [coeff_neg, norm_neg]
  exact hx i

lemma zero (h : 0 ≤ M) : GaussLE (0 : R⸨X⸩) M := by
  intro i
  simpa using h

lemma single {a : R} (i : ℤ) (h : ‖a‖ ≤ M) : GaussLE (single i a) M := by
  intro j
  rw [coeff_single]
  split
  · exact h
  · simpa using (norm_nonneg _).trans h

variable [IsUltrametricDist R]

lemma add (hx : GaussLE x M) (hy : GaussLE y M) : GaussLE (x + y) M := by
  intro i
  rw [coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hy i))

lemma sub (hx : GaussLE x M) (hy : GaussLE y M) : GaussLE (x - y) M := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma sum {ι : Type*} {f : ι → R⸨X⸩} {s : Finset ι} (h : 0 ≤ M)
    (hf : ∀ i ∈ s, GaussLE (f i) M) : GaussLE (∑ i ∈ s, f i) M := by
  intro j
  rw [coeff_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h (fun i hi => hf i hi j)

end GaussLE
end Norm

variable {R : Type*}

namespace GaussLE

variable [SeminormedRing R] {x y : R⸨X⸩} {M N : ℝ}

lemma one [NormOneClass R] : GaussLE (1 : R⸨X⸩) 1 := by
  exact single (a := (1 : R)) 0 (by simp)

lemma ofPower {f : R⟦X⟧} (h : ∀ i, ‖PowerSeries.coeff i f‖ ≤ M) :
    GaussLE (f : R⸨X⸩) M := by
  intro i
  rw [PowerSeries.coeff_coe]
  split
  · simpa using (norm_nonneg _).trans (h 0)
  · exact h _

variable [IsUltrametricDist R]

lemma mul (hx : GaussLE x M) (hy : GaussLE y N) : GaussLE (x * y) (M * N) := by
  intro i
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hx.nonneg hy.nonneg) ?_
  intro j _
  exact (norm_mul_le _ _).trans (mul_le_mul (hx _) (hy _) (norm_nonneg _) hx.nonneg)

lemma pow [NormOneClass R] (hx : GaussLE x M) (n : ℕ) : GaussLE (x ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using (one (R := R))
  | succ n ih => simpa only [pow_succ] using ih.mul hx

end GaussLE

open scoped Polynomial

local notation "laur" => algebraMap R[X] R⸨X⸩

lemma gaussLE_poly_iff [SeminormedCommRing R] (f : R[X]) (M : ℝ) :
    GaussLE (laur f) M ↔ ∀ i, ‖f.coeff i‖ ≤ M := by
  change GaussLE ((f : R⟦X⟧) : R⸨X⸩) M ↔ _
  constructor
  · intro h i
    simpa only [coeff_coe_powerSeries, Polynomial.coeff_coe] using h i
  · intro h
    exact .ofPower (fun i => by rw [Polynomial.coeff_coe]; exact h i)

/-- Highest exponent bound. -/
def DegreeLE [Zero R] (x : R⸨X⸩) (n : ℤ) : Prop :=
  ∀ i, n < i → x.coeff i = 0

namespace DegreeLE

variable [CommRing R] {x y : R⸨X⸩} {m n : ℤ}

lemma mono (hx : DegreeLE x m) (h : m ≤ n) : DegreeLE x n :=
  fun i hi => hx i (h.trans_lt hi)

lemma zero (n : ℤ) : DegreeLE (0 : R⸨X⸩) n := by
  intro i _
  simp

lemma add (hx : DegreeLE x n) (hy : DegreeLE y n) : DegreeLE (x + y) n := by
  intro i h
  rw [coeff_add, hx i h, hy i h, add_zero]

lemma neg (hx : DegreeLE x n) : DegreeLE (-x) n := by
  intro i h
  rw [coeff_neg, hx i h, neg_zero]

lemma single (i : ℤ) (a : R) : DegreeLE (single i a) i := by
  intro j h
  rw [coeff_single, ite_eq_right (Ne.symm h.ne)]

lemma mul (hx : DegreeLE x m) (hy : DegreeLE y n) : DegreeLE (x * y) (m + n) := by
  intro i h
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨j, k⟩ hmem
  have he : j + k = i := (Finset.mem_antidiagonal.mp hmem).2.2
  change x.coeff j * y.coeff k = 0
  by_cases hj : m < j
  · rw [hx j hj, zero_mul]
  · rw [hy k (by omega), mul_zero]

lemma poly (f : R[X]) : DegreeLE (laur f) f.natDegree := by
  intro i h
  change (((f : R⟦X⟧) : R⸨X⸩)).coeff i = 0
  rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma poly_pow (f : R[X]) (n : ℕ) : DegreeLE ((laur f) ^ n) ((f.natDegree : ℤ) * n) := by
  rw [← map_pow, mul_comm]
  exact (poly _).mono (by exact_mod_cast Polynomial.natDegree_pow_le)

end DegreeLE
end LaurentSeries

namespace OAI.NumberTheory.Transcendence.Deep

open LaurentSeries
open scoped Polynomial

section Pole
variable {R : Type*} [CommRing R]

local notation "inc" => algebraMap R[X] R⸨X⸩

/-- Pole filtration piece, corresponding to poles of order ≤`n` on the other
punctures (including ∞). No restriction at the cusp. -/
def PoleLE (D : R[X]) (x : R⸨X⸩) (n : ℕ) : Prop :=
  DegreeLE (inc D ^ n * x) (((D.natDegree : ℤ) + 1) * n)

namespace PoleLE
variable {D : R[X]} {x y : R⸨X⸩} {m n : ℕ}

lemma zero : PoleLE D 0 n := by
  rw [PoleLE, mul_zero]; exact .zero _

lemma add (hx : PoleLE D x n) (hy : PoleLE D y n) : PoleLE D (x + y) n := by
  rw [PoleLE, mul_add]; exact DegreeLE.add hx hy

lemma neg (hx : PoleLE D x n) : PoleLE D (-x) n := by
  rw [PoleLE, mul_neg]; exact DegreeLE.neg hx

lemma sub (hx : PoleLE D x n) (hy : PoleLE D y n) : PoleLE D (x - y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul (hx : PoleLE D x m) (hy : PoleLE D y n) : PoleLE D (x * y) (m + n) := by
  rw [PoleLE, pow_add, mul_mul_mul_comm, Nat.cast_add, mul_add]
  exact DegreeLE.mul hx hy

lemma of_degreeLE (hx : DegreeLE x n) : PoleLE D x n := by
  rw [PoleLE, add_mul, one_mul]
  exact (DegreeLE.poly_pow D n).mul hx

lemma one : PoleLE D 1 n :=
  of_degreeLE ((DegreeLE.single 0 (1 : R)).mono (by omega))

lemma mono (hx : PoleLE D x m) (h : m ≤ n) : PoleLE D x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hx.mul (one (n := k))

lemma poly (f : R[X]) : PoleLE D (inc f) f.natDegree :=
  of_degreeLE (.poly _)

end PoleLE
end Pole

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℂ_[p]
local notation "L" => K⸨X⸩
local notation "ρ" => (p : ℝ)⁻¹
local notation "inc" => algebraMap K[X] L

/-- Slope with constants. -/
structure Slope.Bound (D : K[X]) (x : L) (c : ℕ) (M : ℝ) : Prop where
  bounded : GaussLE x M
  approx (j : ℕ) :
    ∃ a : L, PoleLE D a (c + 2 * p * j) ∧ GaussLE (x - a) (M * ρ ^ j)

/-- Frobenius pole slope at most `2 * p`. -/
def Slope (D : K[X]) (x : L) : Prop := ∃ c M, Slope.Bound D x c M

namespace Slope

variable {D : ℂ_[p][X]} {x y : ℂ_[p]⸨X⸩} {c d : ℕ} {M N : ℝ}

private lemma rho_pos : 0 < ρ := by
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

private lemma rho_lt_one : ρ < 1 := by
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma Bound.mono (h : Bound D x c M) (hc : c ≤ d) (hM : M ≤ N) :
    Bound D x d N where
  bounded := h.bounded.mono hM
  approx j := by
    obtain ⟨a, ha, hea⟩ := h.approx j
    exact ⟨a, ha.mono (by omega),
      hea.mono (mul_le_mul_of_nonneg_right hM (pow_nonneg rho_pos.le _))⟩

lemma Bound.add (hx : Bound D x c M) (hy : Bound D y c M) :
    Bound D (x + y) c M where
  bounded := hx.bounded.add hy.bounded
  approx j := by
    obtain ⟨a, ha, ea⟩ := hx.approx j
    obtain ⟨b, hb, eb⟩ := hy.approx j
    exact ⟨a + b, ha.add hb, by rw [add_sub_add_comm]; exact ea.add eb⟩

lemma Bound.peel (h : Bound D x c M) :
    ∃ a : L, PoleLE D a (c + 2 * p) ∧ GaussLE a M ∧ Bound D (x - a) (c + 2 * p) (M * ρ) := by
  obtain ⟨a, ha, ea⟩ := h.approx 1
  rw [mul_one] at ha
  rw [pow_one] at ea
  have e : GaussLE (x - a) M :=
    ea.mono (mul_le_of_le_one_right h.bounded.nonneg rho_lt_one.le)
  refine ⟨a, ha, ?_, ea, ?_⟩
  · simpa using h.bounded.sub e
  · intro j
    obtain ⟨b, hb, eb⟩ := h.approx (j + 1)
    rw [Nat.mul_succ] at hb
    rw [pow_succ', ← mul_assoc] at eb
    refine ⟨b - a, (hb.mono (by omega)).sub (ha.mono (by omega)), ?_⟩
    simpa using eb

lemma Bound.mul (hx : Bound D x c M) (hy : Bound D y d N) :
    Bound D (x * y) (c + d + 2 * p) (M * N) := by
  refine ⟨hx.bounded.mul hy.bounded, ?_⟩
  intro j
  induction j generalizing x c M with
  | zero =>
    exact ⟨0, .zero, by simpa using hx.bounded.mul hy.bounded⟩
  | succ j ih =>
    obtain ⟨a, ha, ba, xa⟩ := hx.peel
    obtain ⟨b, hb, eb⟩ := hy.approx (j + 1)
    obtain ⟨u, hu, eu⟩ := ih xa
    refine ⟨a * b + u, ?_, ?_⟩
    · exact ((ha.mul hb).mono (by omega)).add
        (hu.mono (by rw [Nat.mul_succ]; omega))
    · rw [show x * y - (a * b + u) = a * (y - b) + ((x - a) * y - u) by ring]
      rw [mul_right_comm M ρ N, mul_assoc, ← pow_succ'] at eu
      refine GaussLE.add ?_ eu
      rw [mul_assoc M]
      exact ba.mul eb

lemma bounded (h : Slope D x) : ∃ M, GaussLE x M := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, h.bounded⟩

lemma of_poleLE (hx : PoleLE D x c) (bx : GaussLE x M) : Slope D x :=
  ⟨c, M, bx, fun j => ⟨x, hx.mono (by omega), by
    rw [sub_self]
    exact .zero (mul_nonneg bx.nonneg (pow_nonneg rho_pos.le _))⟩⟩

lemma add (hx : Slope D x) (hy : Slope D y) : Slope D (x + y) := by
  obtain ⟨c, M, hx⟩ := hx
  obtain ⟨d, N, hy⟩ := hy
  exact ⟨max c d, max M N, (hx.mono (le_max_left ..) (le_max_left ..)).add
    (hy.mono (le_max_right ..) (le_max_right ..))⟩

lemma mul (hx : Slope D x) (hy : Slope D y) : Slope D (x * y) := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.mul hy⟩

lemma zero : Slope D 0 :=
  of_poleLE (c := 0) .zero (.zero le_rfl)

lemma one : Slope D 1 :=
  of_poleLE (c := 0) .one .one

lemma single (i : ℤ) (a : K) : Slope D (single i a) :=
  of_poleLE (c := i.toNat)
    (.of_degreeLE ((DegreeLE.single _ _).mono (by omega)))
    (.single _ le_rfl)

lemma algebraMap_base (a : K) : Slope D (algebraMap K L a) :=
  by rw [LaurentSeries.algebraMap_apply]; exact single 0 a

lemma C (a : K) : Slope D (HahnSeries.C a) :=
  single 0 a

end Slope

def slopeSubalgebra (D : K[X]) : Subalgebra K L where
  carrier := {x | Slope D x}
  add_mem' := Slope.add
  mul_mem' := Slope.mul
  algebraMap_mem' := Slope.algebraMap_base

@[simp] lemma mem_slopeSubalgebra {D : K[X]} {x : L} :
    x ∈ slopeSubalgebra D ↔ Slope D x := Iff.rfl

namespace Slope

variable {D : ℂ_[p][X]} {x y : ℂ_[p]⸨X⸩}

lemma smul (hx : Slope D x) (a : K) : Slope D (a • x) :=
  by
    have eq : a • x = HahnSeries.single 0 a * x := by
      ext
      rw [coeff_smul, coeff_single_mul]
      simp
    rw [eq]
    exact (single _ _).mul hx

lemma neg (hx : Slope D x) : Slope D (-x) :=
  (slopeSubalgebra D).neg_mem hx

lemma sub (hx : Slope D x) (hy : Slope D y) : Slope D (x - y) :=
  (slopeSubalgebra D).sub_mem hx hy

lemma sum {ι : Type*} {f : ι → L} {s : Finset ι} (h : ∀ i ∈ s, Slope D (f i)) :
    Slope D (∑ i ∈ s, f i) :=
  (slopeSubalgebra D).sum_mem h

lemma prod {ι : Type*} {f : ι → L} {s : Finset ι} (h : ∀ i ∈ s, Slope D (f i)) :
    Slope D (∏ i ∈ s, f i) :=
  (slopeSubalgebra D).prod_mem h

lemma pow (hx : Slope D x) (n : ℕ) : Slope D (x ^ n) :=
  (slopeSubalgebra D).pow_mem hx n

lemma poly (f : K[X]) : Slope D (inc f) := by
  obtain ⟨M, hM⟩ := (f.finite_range_coeff.image norm).bddAbove
  exact of_poleLE (.poly f) ((gaussLE_poly_iff _ M).mpr
    fun i => hM ⟨_, ⟨i, rfl⟩, rfl⟩)

/-- Approximants with absolute error. -/
lemma approx (h : Slope D x) :
    ∃ c : ℕ, ∀ j, ∃ a : L, PoleLE D a (c + 2 * p * j) ∧ GaussLE (x - a) (ρ ^ j) := by
  obtain ⟨c, M, h⟩ := h
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hp
  have hk' : M * ρ ^ k ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (lt_trans zero_lt_one hp) k)).mpr hk.le
  refine ⟨c + 2 * p * k, fun j => ?_⟩
  rw [add_assoc, ← mul_add]
  obtain ⟨a, ha, ea⟩ := h.approx (k + j)
  rw [pow_add, ← mul_assoc] at ea
  exact ⟨a, ha, ea.mono (mul_le_of_le_one_left (pow_nonneg rho_pos.le j) hk')⟩

lemma tail (h : Slope D x) (hd : ∀ i, ‖D.coeff i‖ ≤ 1) :
    ∃ c : ℕ, ∀ j n, c + 2 * p * j ≤ n → ∀ k : ℤ, ((D.natDegree : ℤ) + 1) * n < k →
      ‖(inc D ^ n * x).coeff k‖ ≤ ρ ^ j := by
  obtain ⟨c, hc⟩ := h.approx
  refine ⟨c, fun j n hj k hk => ?_⟩
  obtain ⟨a, ha, ea⟩ := hc j
  have e := ((((gaussLE_poly_iff _ _).mpr hd).pow n).mul ea) k
  have ha' : PoleLE D a n := ha.mono hj
  rw [mul_sub, coeff_sub, ha' k hk, sub_zero, one_pow, one_mul] at e
  exact e

lemma polynomial (h : Slope D x) (hd : ∀ i, ‖D.coeff i‖ ≤ 1) (hx0 : 0 ≤ x.orderTop) :
    ∃ c : ℕ, ∀ j n, c + 2 * p * j ≤ n → ∃ P : K[X],
      P.natDegree ≤ (D.natDegree + 1) * n ∧ GaussLE (inc D ^ n * x - inc P) (ρ ^ j) := by
  obtain ⟨c, hc⟩ := h.tail hd
  refine ⟨c, fun j n hj => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : K⟦X⟧, x = g := by
    refine ⟨PowerSeries.mk (fun i => x.coeff i), ?_⟩
    ext k
    rw [PowerSeries.coeff_coe]
    split
    · exact coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr ‹_›).trans_le hx0)
    · rw [PowerSeries.coeff_mk]
      simp only [Int.natCast_natAbs, abs_of_nonneg (by omega : 0 ≤ k)]
  let f := (D : K⟦X⟧) ^ n * g
  have e : inc D ^ n * x = f := by
    rw [hg, show (f : L) = _ from map_mul (ofPowerSeries ℤ K) ((D : K⟦X⟧) ^ n) g, map_pow]
    rfl
  let N := (D.natDegree + 1) * n
  refine ⟨PowerSeries.trunc (N + 1) f, Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt f N), ?_⟩
  rw [e]
  change GaussLE ((f : L) - ((PowerSeries.trunc (N + 1) f : K⟦X⟧) : L)) _
  rw [← map_sub]
  apply GaussLE.ofPower
  intro i
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split
  · rw [sub_self, norm_zero]; exact pow_nonneg rho_pos.le _
  · have hi : (D.natDegree + 1) * n < i := by unfold N at *; omega
    have z := hc j n hj i (by exact_mod_cast hi)
    rw [e, coeff_coe_powerSeries] at z
    rwa [sub_zero]

end Slope
end OAI.NumberTheory.Transcendence.Deep
