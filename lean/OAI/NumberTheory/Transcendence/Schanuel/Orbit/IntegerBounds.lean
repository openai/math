module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Estimates
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.NumDen
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Fields.Automorphism
-- We use the private large-box integer-polynomial lemmas.
import all OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Index
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Detecting small integers by a large-box test

We work over an integral polynomial ring `ℤ[A]` inside `ℂ`, and
use integrality and an upper bound in a box on images under
automorphisms of `ℂ`. We give a rigidity lemma for elements of
the fraction field: under strong enough bounds (on numerator
and denominator) we get an ordinary integer, with no loss.
The box estimates use outer degree bounds for integral polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField

variable {m : ℕ}

local notation "Poly" => MvPolynomial (Fin m) ℤ
variable {A : Fin m → ℂ} {R : ℝ}
local notation "K" => adjoin ℚ (Set.range A)

/-- Algebra structure evaluating at `A`. -/
public abbrev action (A : Fin m → ℂ) : Algebra Poly ℂ :=
  (aeval A).toRingHom.toAlgebra

/-- The integral closure in `ℂ` of the ring of integer polynomials at `A`. -/
@[expose] public def solids (A : Fin m → ℂ) : Subring ℂ :=
  let _ := action A
  (integralClosure Poly ℂ).toSubring

public theorem solid_poly (P : Poly) : aeval A P ∈ solids A := by
  let _ := action A
  exact (integralClosure Poly ℂ).algebraMap_mem _

/-- The joint integrality and archimedean test. -/
public structure Stone (A : Fin m → ℂ) (R : ℝ) (x : ℂ) (B : ℝ) : Prop where
  solid : x ∈ solids A
  test (σ : Gal(ℂ/ℚ)) (h : ∀ i, ‖σ (A i)‖ ≤ 2 * R) : ‖σ x‖ ≤ B

variable {x : ℂ} {B : ℝ}

public theorem Stone.weaken (h : Stone A R x B) {B' : ℝ} (hB : B ≤ B') :
    Stone A R x B' :=
  ⟨h.solid, fun σ hs => (h.test σ hs).trans hB⟩

public theorem Stone.pow (h : Stone A R x B) (n : ℕ) :
    Stone A R (x ^ n) (B ^ n) where
  solid := pow_mem h.solid _
  test σ hs := by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.test σ hs) _

public theorem stone_of_pow {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B)
    (h : Stone A R (x ^ n) (B ^ n)) : Stone A R x B where
  solid := by
    let _ := action A
    exact IsIntegral.of_pow hn h.solid
  test σ hs := by
    have := h.test σ hs
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' hB this

public theorem stone_sum {ι : Type} (s : Finset ι) {x : ι → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Stone A R (x i) (b i)) :
    Stone A R (∑ i ∈ s, x i) (∑ i ∈ s, b i) where
  solid := sum_mem fun i hi => (h i hi).solid
  test σ hs := by
    rw [map_sum]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => (h i hi).test σ hs)

public theorem stone_prod {ι : Type} (s : Finset ι) {x : ι → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Stone A R (x i) (b i)) :
    Stone A R (∏ i ∈ s, x i) (∏ i ∈ s, b i) where
  solid := prod_mem fun i hi => (h i hi).solid
  test σ hs := by
    rw [map_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i hi => (h i hi).test σ hs

public theorem aeval_mem (P : Poly) : aeval A P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ _
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X _ i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (subset_adjoin _ _ (Set.mem_range_self i))

public theorem arch_poly (σ : Gal(ℂ/ℚ)) (P : Poly) :
    σ (aeval A P) = aeval (σ ∘ A) P :=
  comp_aeval_apply _ (σ.toAlgHom.restrictScalars ℤ) _

public theorem Stone.move (h : Stone A R x B) (τ : Gal(ℂ/K)) :
    Stone A R (τ x) B where
  solid := by
    let _ := action A
    let f : ℂ →ₐ[Poly] ℂ :=
      { τ.toAlgHom.toRingHom with
        commutes' := fun P => τ.commutes ⟨_, aeval_mem P⟩ }
    exact (isIntegral_algHom_iff f f.injective).mpr h.solid
  test σ hs := h.test ((τ.restrictScalars ℚ).trans σ) (by
    intro i
    change ‖σ (τ (A i))‖ ≤ _
    have hi : τ (A i) = A i :=
      τ.commutes ⟨_, subset_adjoin _ _ (Set.mem_range_self i)⟩
    rw [hi]
    exact hs i)

/-! ### Fractions -/

public theorem box_inj (hA : AlgebraicIndependent ℚ A) :
    Function.Injective (aeval A : Poly →ₐ[ℤ] ℂ) :=
  hA.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)

private theorem fraction (hA : AlgebraicIndependent ℚ A) (hx : x ∈ K) :
    (∃ P Q : Poly, IsRelPrime P Q ∧ Q ≠ 0 ∧ x * aeval A Q = aeval A P) ∧
    (x ∈ solids A → ∃ P : Poly, aeval A P = x) := by
  let _ := action A
  have hi : Function.Injective (algebraMap Poly ℂ) := box_inj hA
  let f : FractionRing Poly →ₐ[Poly] ℂ :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  let F : IntermediateField ℚ ℂ := f.toRingHom.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _)
  have h : K ≤ F := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (f.commutes (X i)).trans (aeval_X A i)⟩
  obtain ⟨y, rfl⟩ : ∃ y, f y = x := h hx
  constructor
  · obtain ⟨P, Q, hp, hy⟩ := IsFractionRing.exists_reduced_fraction Poly y
    refine ⟨P, Q, hp, mem_nonZeroDivisors_iff_ne_zero.mp Q.property, ?_⟩
    have hmul := congrArg f (IsLocalization.mk'_spec (FractionRing Poly) P Q)
    rw [hy, map_mul, f.commutes, f.commutes] at hmul
    exact hmul
  · intro hy
    have : IsIntegral Poly y := (isIntegral_algHom_iff f f.injective).mp hy
    obtain ⟨P, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
    exact ⟨P, (f.commutes P).symm⟩

open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc Metric Real in
private theorem outer (hA : AlgebraicIndependent ℚ A) (hR : 0 < R) (hB : 0 < B)
    {P : Poly} (ne : P ≠ 0)
    (test : ∀ σ : Gal(ℂ/ℚ), (∀ i, ‖σ (A i)‖ ≤ 2 * R) → ‖σ (aeval A P)‖ ≤ B) :
    R ^ P.totalDegree ≤ B := by
  rw [← logb_le_logb (b := 2) (by norm_num) (by positivity) hB, logb_pow, mul_comm]
  apply PolynomialGap.outer_degree _ ne
  intro x hx
  rw [rpow_logb zero_lt_two (by norm_num) hB]
  change ‖aeval x P‖ ≤ B
  -- Compare PolynomialGap.point
  have cont : Continuous (fun z : Fin m → ℂ => ‖aeval z P‖) := by
    simpa only [eval_map] using! (map (algebraMap ℤ ℂ) P).continuous_eval.norm
  have op : IsOpen (ball 0 (2 * R) ∩ {z : Fin m → ℂ | B < ‖aeval z P‖}) :=
    isOpen_ball.inter (isOpen_lt continuous_const cont)
  have hd : dist x 0 ≤ R :=
    (dist_pi_le_iff hR.le).mpr fun i => by
      rw [dist_eq_norm, ← rpow_logb zero_lt_two (by norm_num) hR]
      exact hx i
  by_contra! hb
  have h2 : 0 < 2 * R := by positivity
  obtain ⟨y, ⟨hy, hb⟩, ind⟩ := PolynomialGap.dense.inter_open_nonempty _ op
    ⟨x, hd.trans_lt (by linarith), hb⟩
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hA ind
  obtain rfl : σ ∘ A = y := funext hσ
  change B < ‖aeval (σ ∘ A) P‖ at hb
  rw [← arch_poly] at hb
  exact hb.not_ge (test σ fun i => by
    simpa using (dist_pi_le_iff h2.le).mp (mem_ball.mp hy).le i)

private theorem tdPow {P : Poly} (hp : P ≠ 0) (n : ℕ) :
    (P ^ n).totalDegree = n * P.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

/-- A high-power divisor of a small polynomial must be a small integer. -/
private theorem divisor (hA : AlgebraicIndependent ℚ A) (hR : 1 ≤ R)
    (hB : 0 < B) (small : B < R) {n : ℕ} (hn : 0 < n)
    {P D : Poly} (dvd : P ^ n ∣ D)
    {y : ℂ} (ne : y ≠ 0) (h : Stone A R y B) (hd : aeval A D = y ^ n) :
    ∃ c : ℤ, aeval A P = c ∧ c ≠ 0 ∧ |(c : ℝ)| ≤ B := by
  have dn : D ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact pow_ne_zero _ ne hd.symm
  have htest : Stone A R (aeval A D) (B ^ n) := hd.symm ▸ h.pow n
  have hr : 0 < R := by positivity
  have dl : D.totalDegree < n := by
    by_contra! ge
    exact (pow_lt_pow_left₀ small hB.le hn.ne').not_ge
      ((pow_le_pow_right₀ hR ge).trans (outer hA hr (by positivity) dn htest.test))
  obtain ⟨U, rfl⟩ := dvd
  have ⟨pn, un⟩ := mul_ne_zero_iff.mp dn
  have hp : P ≠ 0 := fun h => pn (by rw [h, zero_pow hn.ne'])
  rw [totalDegree_mul_of_isDomain pn un, tdPow hp] at dl
  have deg : P.totalDegree = 0 := by
    by_contra h
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h)
    omega
  obtain ⟨c, rfl⟩ : ∃ c, P = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp deg⟩
  have hc : c ≠ 0 := fun h => hp (by rw [h, map_zero])
  refine ⟨c, by simp, hc, ?_⟩
  have hcp : 0 < |(c : ℝ)| ^ n := by positivity
  have hu : R ^ U.totalDegree ≤ B ^ n / |(c : ℝ)| ^ n := by
    refine outer hA hr (by positivity) un fun σ hs => (le_div_iff₀' hcp).mpr ?_
    simpa [aeval_C] using htest.test σ hs
  have := (le_div_iff₀ hcp).mp ((one_le_pow₀ hR).trans hu)
  rw [one_mul] at this
  exact le_of_pow_le_pow_left₀ hn.ne' hB.le this

/-- A small quotient lying in the rational function field, with very small
denominator which becomes rational over the coordinates upon taking a power,
is a small integer. -/
public theorem window (hA : AlgebraicIndependent ℚ A) (hR : 2 ≤ R)
    (hB : 0 < B) (small : B < R) (hx : x ∈ K)
    {δ : ℂ} (ne : δ ≠ 0) {n : ℕ} (hn : 0 < n) (mem : δ ^ n ∈ K)
    (little : Stone A R δ (3 / 2)) (h : Stone A R (δ * x) B) :
    ∃ c : ℤ, x = c ∧ |(c : ℝ)| ≤ B := by
  by_cases z : x = 0
  · exact ⟨0, by simp [z], by simpa using hB.le⟩
  obtain ⟨P, Q, rel, -, hp⟩ := (fraction hA hx).1
  obtain ⟨D, hd⟩ := (fraction hA mem).2 (little.pow n).solid
  have mem' : (δ * x) ^ n ∈ K := by rw [mul_pow]; exact mul_mem mem (pow_mem hx n)
  obtain ⟨N, hN⟩ := (fraction hA mem').2 (h.pow n).solid
  have eq : P ^ n * D = Q ^ n * N := by
    apply box_inj hA
    rw [map_mul, map_pow, map_mul, map_pow, hd, hN, ← hp]
    ring
  have rel' : IsRelPrime (P ^ n) (Q ^ n) := rel.pow
  have dvd : P ^ n ∣ N := rel'.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_right ..)
  have dvd' : Q ^ n ∣ D := rel'.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right ..)
  have hr : 1 ≤ R := by linarith
  obtain ⟨p, hp', -, bp⟩ := divisor hA hr hB small hn dvd (mul_ne_zero ne z) h hN
  obtain ⟨q, hq, nz, bq⟩ := divisor hA hr (by norm_num) (by linarith) hn dvd' ne little hd
  have b : |q| < 2 := by exact_mod_cast bq.trans_lt (show (3 / 2 : ℝ) < 2 by norm_num)
  rw [hp', hq] at hp
  rw [abs_lt] at b
  rcases (by omega : q = 1 ∨ q = -1) with rfl | rfl
  · exact ⟨p, by simpa using hp, bp⟩
  · exact ⟨-p, by simpa using congrArg Neg.neg hp, by simpa using bp⟩

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
