module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.RingTheory.Frobenius.KahlerBasis
public import OAI.RingTheory.PowerSeries.Jet
import Mathlib.Algebra.CharP.Basic

/-!
# Lifting a p-basis to formal series

The values of a ring map into formal series are determined by its constant term
and the lifted coordinates of a p-basis. The basis may be infinite, since at
any fixed order only finitely many coordinates affect a given element.
The first nonzero difference between lifts is computed by partial derivatives.
-/

public section
noncomputable section

namespace OAI.RingTheory.Frobenius

@[expose] public section Dependence

universe v

variable {p : ℕ} {ι R S : Type*} [CommRing R] [CommRing S] {x : ι → R}
open OAI.RingTheory.Frobenius.PBasis Finset

namespace PSpans

variable [Fact p.Prime] [CharP R p] (hx : PSpans p x)

open scoped Classical in
/-- Finite list of coordinates needed to express r over `(p^n)`th powers. -/
def coordinates (r : R) (n : ℕ) : Finset ι :=
  (hx.pow n r).choose.support.biUnion fun e => e.val.support

/-- To determine a ring map on r, its values on `(p^n)`th powers and on the
coordinates `deps hx r n` suffice. -/
theorem eq_of_coordinates (r : R) (n : ℕ) (f g : R →+* S)
    (hh : ∀ a, f (a ^ (p ^ n)) = g (a ^ (p ^ n)))
    (he : ∀ i ∈ hx.coordinates r n, f (x i) = g (x i)) :
    f r = g r := by
  classical
  let c := (hx.pow n r).choose
  have repr : PBasis.pExpansion _ x c = r := (hx.pow n r).choose_spec
  rw [← repr]
  simp only [PBasis.pExpansion, map_finsuppSum]
  refine sum_congr rfl fun e hec => ?_
  beta_reduce
  rw [map_mul, map_mul, hh, PBasis.map_powMonomial, PBasis.map_powMonomial]
  exact congrArg _ (PBasis.powMonomial_congr fun i hi => he i (mem_biUnion.mpr ⟨e, hec, hi⟩))

theorem sub_mem_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, (f a - g a) ^ (p ^ n) ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I) :
    f r - g r ∈ I := by
  cases subsingleton_or_nontrivial S
  · rw [Subsingleton.elim (f r - g r) 0]
    exact zero_mem _
  have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  let q := Ideal.Quotient.mk I
  refine Ideal.Quotient.eq.mp
    (hx.eq_of_coordinates r n (q.comp f) (q.comp g) ?_ fun i hi => Ideal.Quotient.eq.mpr (he i hi))
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, map_pow f, map_pow g]
  apply Ideal.Quotient.eq.mpr
  rw [← sub_pow_char_pow]
  exact h a

theorem sub_mem_pow_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, f a - g a ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I ^ n) :
    f r - g r ∈ I ^ n :=
  hx.sub_mem_of_coordinates r n f g (I ^ n)
    (fun a => Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      (Ideal.pow_mem_pow (h a) _))
    he

end PSpans

namespace PBasis

variable [Fact p.Prime] [CharP R p]

/-- Agreement modulo a power of the ideal on finitely many coordinates suffices
for agreement on a chosen element, provided the maps agree modulo the ideal. -/
theorem exists_finite_coordinates (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) - g (x i) ∈ I ^ n) →
      f r - g r ∈ I ^ n :=
  ⟨_, fun _ _ => hx.spans.sub_mem_pow_of_coordinates r n⟩

/-- For a nilpotent ideal the finite-coordinate test gives equality of the images. -/
theorem exists_finite_coordinates_of_nilpotent (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      I ^ n = ⊥ →
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) = g (x i)) →
      f r = g r := by
  obtain ⟨s, hs⟩ := exists_finite_coordinates.{v} hx r n
  refine ⟨s, fun S _ f g I hI h => ?_⟩
  simpa only [hI, Ideal.mem_bot, sub_eq_zero] using hs S f g I h

end PBasis

end Dependence

/-!
## Series-valued maps on a ring with p-basis

Lifts into series are parametrized by the lifted coordinate values
(`PBasis.existsUnique_mvSeriesLift` and `PBasis.existsUnique_seriesLift`).
We define the absolute Taylor series map `PBasis.taylor`.
-/

section Lifting

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R}

section Mv

open _root_.MvPowerSeries

variable {σ : Type*}

theorem PSpans.mvSeries_coeff_eq_of_coordinates (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (r : R) (he : ∀ i ∈ hx.coordinates r n, ∀ d, d.degree ≤ n →
      coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  rw [← PowerSeries.jet_eq_iff, PowerSeries.jet, Ideal.Quotient.eq]
  refine hx.sub_mem_of_coordinates r n f g _ ?_ fun i hi =>
    Ideal.Quotient.eq.mp (PowerSeries.jet_eq_iff.mpr (he i hi))
  intro a
  rw [PowerSeries.mem_jetIdeal_iff]
  exact le_trans
    (Nat.cast_le.mpr (Nat.lt_pow_self (Fact.out : 1 < p)))
    (le_order_pow_of_constantCoeff_eq_zero _ (by rw [map_sub, hc, sub_self]))

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem PSpans.mvSeries_coeff_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  exact fun r => hx.mvSeries_coeff_eq_of_coordinates hc n r fun i _ => he i

theorem PSpans.mvSeries_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : PBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into multivariate formal power series. -/
theorem PBasis.existsUnique_mvSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i := by
  let D (n : ℕ) := { g : R →+* PowerSeries.Jet σ A n // ∀ i, g (x i) = PowerSeries.jet n (y i) }
  let base (n : ℕ) : R →+* PowerSeries.Jet σ A n := (PowerSeries.jet n).comp (C.comp f)
  let g₀ : D 0 :=
    ⟨base 0, fun i ↦ PowerSeries.jet_zero_eq_iff.mpr
      (by rw [RingHom.comp_apply, constantCoeff_C, hy])⟩
  have step (n : ℕ) (g : D n) :
      ∃ g' : D (n + 1), (PowerSeries.jetCut (Nat.le_succ n)).comp g'.val = g.val := by
    have hchar : (p : PowerSeries.Jet σ A (n + 1)) = 0 := by
      rw [← map_natCast (base _), CharP.cast_eq_zero, map_zero]
    have := isFrobeniusExponent_of_cast_eq_zero hchar
    obtain ⟨g', ⟨hc, he⟩, -⟩ := hx.existsUnique_lift_of_frob
      (PowerSeries.jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_surjective (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) g.val
      (fun i ↦ PowerSeries.jet (n + 1) (y i)) (fun i ↦ by rw [PowerSeries.jetCut_jet, g.property])
    exact ⟨⟨g', he⟩, hc⟩
  choose s hs using step
  let seq (n : ℕ) : D n := Nat.rec g₀ s n
  obtain ⟨g, hg⟩ := PowerSeries.exists_jet_ringHom (fun n ↦ (seq n).val) (fun n ↦ hs n _)
  have hc (r : R) : constantCoeff (g r) = f r := by
    rw [← constantCoeff_C (σ := σ) (f r), ← PowerSeries.jet_zero_eq_iff]
    exact hg 0 r
  have he (i : ι) : g (x i) = y i :=
    PowerSeries.jet_ext (fun n ↦ (hg n _).trans ((seq n).property i))
  refine ⟨g, ⟨hc, he⟩, ?_⟩
  rintro g' ⟨hc', he'⟩
  exact hx.spans.mvSeries_ext
    (fun r ↦ (hc' r).trans (hc r).symm) (fun i ↦ (he' i).trans (he i).symm)

/-- Lift sending `x` to `y`, into multivariate formal power series. -/
noncomputable def PBasis.mvSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose

theorem PBasis.constantCoeff_mvSeriesLift (r : R) :
    constantCoeff (hx.mvSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.1 r

theorem PBasis.mvSeriesLift_x (i : ι) :
    hx.mvSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.2 i

end

variable (hx : PBasis p x)

/-- The absolute Taylor map. -/
@[expose] noncomputable def PBasis.taylor : R →+* MvPowerSeries ι R :=
  hx.mvSeriesLift (RingHom.id _) (fun i => C (x i) + X i) (by simp)

theorem PBasis.constantCoeff_taylor (r : R) :
    constantCoeff (hx.taylor r) = r :=
  hx.constantCoeff_mvSeriesLift _ _ _ _

theorem PBasis.taylor_x (i : ι) :
    hx.taylor (x i) = C (x i) + X i :=
  hx.mvSeriesLift_x _ _ _ _

end Mv

open _root_.PowerSeries

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem PSpans.series_coeff_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d ≤ n → coeff d (f r) = coeff d (g r) := by
  intro r d hd
  refine hx.mvSeries_coeff_ext (σ := Unit) (f := f) (g := g) hc n ?_ r (Finsupp.single () d)
    (by simpa)
  intro i e
  rw [Finsupp.unique_single e]
  intro he'
  exact he i (e default) (by simpa using he')

theorem PSpans.series_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : PBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into formal power series. -/
theorem PBasis.existsUnique_seriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvSeriesLift (σ := Unit) f y hy

/-- Lift sending `x` to `y`, into formal power series. -/
noncomputable def PBasis.seriesLift : R →+* PowerSeries A :=
  hx.mvSeriesLift (σ := Unit) f y hy

theorem PBasis.constantCoeff_seriesLift (r : R) :
    constantCoeff (hx.seriesLift f y hy r) = f r :=
  hx.constantCoeff_mvSeriesLift (σ := Unit) f y hy r

theorem PBasis.seriesLift_x (i : ι) :
    hx.seriesLift f y hy (x i) = y i :=
  hx.mvSeriesLift_x (σ := Unit) f y hy i

end Lifting

/-!
## Linearization of maps into series

At the first differing order, the dependence of coefficients on
coordinates is linear with partial-derivative coefficients.
-/

section Linearization

open _root_.MvPowerSeries in
private lemma coeff_mul_vanish_left {σ A : Type*} [CommSemiring A] (f g : MvPowerSeries σ A)
    (d : σ →₀ ℕ) (h : ∀ e, e.degree < d.degree → coeff e f = 0) :
    coeff d (f * g) = coeff d f * constantCoeff g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (d, 0) (by simp)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨a, b⟩ hab hn
    have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
    apply mul_eq_zero_of_left
    apply h
    rw [← hab', map_add]
    have hb : b ≠ 0 := by rintro rfl; simp at hab'; exact hn (by rw [hab'])
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hb))

namespace PBasis

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R} (hx : PBasis p x)

section Mv

variable {σ : Type*}

open _root_.MvPowerSeries

local notation "coef" => MvPowerSeries.coeff

lemma diff_mvSeries_coeff (φ ψ : R →+* MvPowerSeries σ A) (d : σ →₀ ℕ)
    (hc : ∀ r, constantCoeff (φ r) = constantCoeff (ψ r))
    (he : ∀ i e, e.degree < d.degree → coef e (φ (x i)) = coef e (ψ (x i))) (r : R) :
    coef d (φ r) - coef d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * (coef d (φ (x i)) - coef d (ψ (x i))) := by
  have h (a : R) : ∀ e, e.degree < d.degree → coef e (φ a - ψ a) = 0 := by
    intro e hed
    rw [_root_.map_sub, sub_eq_zero]
    exact hx.spans.mvSeries_coeff_ext hc e.degree
      (fun i k hk => he i k (hk.trans_lt hed)) a e le_rfl
  let : Module R A := Module.compHom A (constantCoeff.comp φ)
  let d₀ := AddMonoidHom.mk' (fun a => coef d (φ a) - coef d (ψ a)) (by
    intros
    simp only [_root_.map_add]
    rw [add_sub_add_comm])
  let D : Derivation ℤ R A := Derivation.mk' d₀.toIntLinearMap (by
    intro a b
    change coef d _ - coef d _ = constantCoeff (φ a) * (coef d _ - coef d _) +
      constantCoeff (φ b) * (coef d _ - coef d _)
    rw [map_mul φ, map_mul ψ, ← map_sub, ← map_sub, ← map_sub,
      show φ a * φ b - ψ a * ψ b = (φ b - ψ b) * φ a + (φ a - ψ a) * ψ b by
        rw [sub_mul, sub_mul, mul_comm _ (φ a), mul_comm _ (φ a), sub_add_sub_cancel],
      map_add, coeff_mul_vanish_left _ _ _ (h b), coeff_mul_vanish_left _ _ _ (h a), ← hc,
      mul_comm, mul_comm _ (constantCoeff (φ b))])
  exact hx.derivation_eq_sum D r

lemma mvSeries_coeff_single (φ : R →+* MvPowerSeries σ A) (j : σ) (r : R) :
    coef (Finsupp.single j 1) (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * coef (Finsupp.single j 1) (φ (x i)) := by
  have hd : (Finsupp.single j 1 : σ →₀ ℕ) ≠ 0 := by simp
  have he (a : R) (e : σ →₀ ℕ) (he : e.degree < (Finsupp.single j 1).degree) :
      coef e (φ a) = coef e (C (constantCoeff (φ a))) := by
    simp [Finsupp.degree_eq_zero_iff] at he
    rw [he, coeff_zero_C, coeff_zero_eq_constantCoeff_apply]
  simpa only [RingHom.comp_apply, coeff_C_of_ne_zero hd, sub_zero] using
    hx.diff_mvSeries_coeff φ (C.comp (constantCoeff.comp φ)) (Finsupp.single j 1)
      (fun a => (constantCoeff_C _).symm) (fun i => he (x i)) r

lemma coeff_taylor_single (j : ι) (r : R) :
    coef (Finsupp.single j 1) (hx.taylor r) = hx.partialDeriv j r := by
  classical
  have hd : (Finsupp.single j 1 : ι →₀ ℕ) ≠ 0 := by simp
  rw [hx.mvSeries_coeff_single]
  simp_rw [constantCoeff_taylor, taylor_x, map_add, coeff_C_of_ne_zero hd, zero_add,
    coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (Finsupp.notMem_support_iff.mp h).symm

end Mv

open _root_.PowerSeries

local notation "coef" => PowerSeries.coeff

lemma diff_series_coeff (φ ψ : R →+* PowerSeries A) (d : ℕ)
    (hc : ∀ r, constantCoeff (φ r) = constantCoeff (ψ r))
    (he : ∀ i e, e < d → coef e (φ (x i)) = coef e (ψ (x i))) (r : R) :
    coef d (φ r) - coef d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * (coef d (φ (x i)) - coef d (ψ (x i))) := by
  refine hx.diff_mvSeries_coeff (σ := Unit) φ ψ (Finsupp.single () d) hc ?_ r
  intro i e
  rw [Finsupp.unique_single e]
  intro h
  exact he i (e default) (by simpa using h)

lemma series_coeff_one (φ : R →+* PowerSeries A) (r : R) :
    coef 1 (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * coef 1 (φ (x i)) :=
  hx.mvSeries_coeff_single (σ := Unit) φ () r

lemma coeff_one_seriesLift (f : R →+* A) (y : ι → PowerSeries A)
    (hy : ∀ i, constantCoeff (y i) = f (x i)) (r : R) :
    coef 1 (hx.seriesLift f y hy r) =
      ∑ i ∈ (hx.gradient r).support, f (hx.partialDeriv i r) * coef 1 (y i) := by
  rw [hx.series_coeff_one]
  simp_rw [constantCoeff_seriesLift, seriesLift_x]

end PBasis

end Linearization

end OAI.RingTheory.Frobenius
