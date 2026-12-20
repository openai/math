module

public import Mathlib.FieldTheory.Perfect
public import OAI.RingTheory.Frobenius.Lift
import Mathlib.Algebra.CharP.Basic
import OAI.RingTheory.Frobenius.SeriesLift
public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.RingTheory.PowerSeries.Jet

/-!
# Lifting a homomorphism to a formal power series ring

A homomorphism into the coefficient ring lifts uniquely to multivariate power
series once the lifts of a finite p-basis are specified. The construction for
arbitrary bases in `Frobenius.SeriesLift` specializes via the equivalence of
finite tuples and finitely supported expansions. Uniqueness for p-spanning
families also shows that perfect subrings map to constant series.
-/

public section

namespace OAI.RingTheory.Frobenius

section Lift

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Finite ι] [Fact p.Prime] [CharP R p] {x : ι → R}

/-- A p-spanning family determines lifts across a kernel killed by Frobenius. -/
theorem IsPSpanning.ext_of_lift {B : Type*} [CommRing B]
    (hx : IsPSpanning p x) (π : A →+* B) (hker : ∀ a, π a = 0 → a ^ p = 0)
    {f g : R →+* A} (h : π.comp f = π.comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  refine hx.ringHom_ext ?_ he
  intro r
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have : CharP A p := by
    apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
  apply hker
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h r

section Mv

open _root_.MvPowerSeries OAI.RingTheory.PowerSeries
variable {σ : Type*}

theorem IsPSpanning.jet_ext (hx : IsPSpanning p x) {n : ℕ} {f g : R →+* Jet σ A n}
    (h : (jetCut (Nat.zero_le n)).comp f = (jetCut (Nat.zero_le n)).comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  induction n with
  | zero =>
    ext r
    simpa only [RingHom.comp_apply, jetCut_self] using DFunLike.congr_fun h r
  | succ n ih =>
    refine hx.ext_of_lift (jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) ?_ he
    apply ih
    · ext r
      simpa only [RingHom.comp_apply, jetCut_trans] using DFunLike.congr_fun h r
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, he]

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem IsPSpanning.mvPowerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).mvSeries_coeff_ext hc n he

theorem IsPSpanning.mvPowerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvPowerSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into multivariate formal power series. -/
theorem IsPBasis.existsUnique_mvPowerSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  (pBasis_iff_finite.mpr hx).existsUnique_mvSeriesLift f y hy

/-- Lift sending `x` to `y`, into multivariate formal power series. -/
noncomputable def IsPBasis.mvPowerSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose

theorem IsPBasis.constantCoeff_mvPowerSeriesLift (r : R) :
    constantCoeff (hx.mvPowerSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.1 r

theorem IsPBasis.mvPowerSeriesLift_x (i : ι) :
    hx.mvPowerSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.2 i

end
end Mv

open _root_.PowerSeries

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem IsPSpanning.powerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d ≤ n → coeff d (f r) = coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).series_coeff_ext hc n he

theorem IsPSpanning.powerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvPowerSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into formal power series. -/
theorem IsPBasis.existsUnique_powerSeriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvPowerSeriesLift (σ := Unit) f y hy

/-- Lift sending `x` to `y`, into formal power series. -/
noncomputable def IsPBasis.powerSeriesLift : R →+* PowerSeries A :=
  hx.mvPowerSeriesLift (σ := Unit) f y hy

theorem IsPBasis.constantCoeff_powerSeriesLift (r : R) :
    constantCoeff (hx.powerSeriesLift f y hy r) = f r :=
  hx.constantCoeff_mvPowerSeriesLift (σ := Unit) f y hy r

theorem IsPBasis.powerSeriesLift_x (i : ι) :
    hx.powerSeriesLift f y hy (x i) = y i :=
  hx.mvPowerSeriesLift_x (σ := Unit) f y hy i

end Lift

section Perfect

/-! ## Maps from perfect rings to constants -/

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]

open _root_.MvPowerSeries in
theorem mvPowerSeries_apply_of_perfect {ι : Type*} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* MvPowerSeries ι S) (x : k) :
    σ (f x) = C (constantCoeff (σ (f x))) := by
  classical
  have h : IsPSpanning p (Empty.elim : Empty → k) := by
    intro a
    refine ⟨Pi.single 0 ((powMulEquiv k p).symm a), ?_⟩
    rw [pSum_single, pMonomial_zero, mul_one, powMulEquiv_symm_pow_p]
  have e : σ.comp f = C.comp (constantCoeff.comp (σ.comp f)) := by
    refine h.mvPowerSeries_ext ?_ (fun i ↦ i.elim)
    simp
  exact DFunLike.congr_fun e x

open _root_.PowerSeries in
theorem powerSeries_apply_of_perfect (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* PowerSeries S) (x : k) :
    σ (f x) = C (constantCoeff (σ (f x))) :=
  mvPowerSeries_apply_of_perfect (ι := Unit) p f σ x

end Perfect

end OAI.RingTheory.Frobenius
