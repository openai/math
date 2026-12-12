module

public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# ℤ localized at a rational prime

The Mathlib localization subalgebra of ℚ at the prime ideal of ℤ.
In particular, gives the natural algebra structure on ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations

variable (p : ℕ)

def LocalInt.primeIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}

variable [Fact p.Prime]

namespace LocalInt

instance : (primeIdeal p).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Int.prime_iff_natAbs_prime.mpr
    (by simpa using (Fact.out : p.Prime)))

lemma ne_bot : primeIdeal p ≠ ⊥ := by
  rw [primeIdeal, Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

instance : (primeIdeal p).IsMaximal :=
  IsPrime.to_maximal_ideal (ne_bot p)

abbrev denom : Submonoid ℤ := (primeIdeal p).primeCompl

lemma mem_denom (a : ℤ) : a ∈ denom p ↔ ¬ (p : ℤ) ∣ a :=
  not_congr Ideal.mem_span_singleton

open scoped nonZeroDivisors

lemma mem_nonZeroDivisors : denom p ≤ ℤ⁰ :=
  Ideal.primeCompl_le_nonZeroDivisors _

abbrev subalg : Subalgebra ℤ ℚ :=
  Localization.subalgebra ℚ (denom p) (mem_nonZeroDivisors p)

end LocalInt

/-- The integers localized at p. -/
abbrev LocalInt : Type := LocalInt.subalg p

namespace LocalInt

open scoped nonZeroDivisors
open IsLocalRing

instance : IsDiscreteValuationRing (LocalInt p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (ne_bot p) _

lemma isUnit_intCast (a : ℤ) : IsUnit (a : LocalInt p) ↔ ¬ (p : ℤ) ∣ a := by
  rw [← mem_denom]
  simpa using IsLocalization.AtPrime.isUnit_to_map_iff (LocalInt p) (primeIdeal p) a

lemma isUnit_natCast (a : ℕ) : IsUnit (a : LocalInt p) ↔ ¬ p ∣ a := by
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using isUnit_intCast p a

lemma maximalIdeal_eq : maximalIdeal (LocalInt p) = Ideal.span {(p : LocalInt p)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (primeIdeal p)]
  conv => lhs; arg 2; rw [primeIdeal]
  rw [Ideal.map_span, Set.image_singleton]
  simp

lemma p_mem_maximalIdeal : (p : LocalInt p) ∈ maximalIdeal (LocalInt p) := by
  rw [maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self _

variable {R : Type*} [CommRing R]

instance : Subsingleton (LocalInt p →+* R) :=
  ⟨fun _ _ => IsLocalization.ringHom_ext (denom p) <| Subsingleton.elim ..⟩

variable (R) in
/-- Map to a local ring of residue characteristic p. -/
def lift [IsLocalRing R] (h : (p : R) ∈ maximalIdeal R) : LocalInt p →+* R :=
  IsLocalization.lift (M := denom p) (g := algebraMap ℤ R) fun a => by
    have le : primeIdeal p ≤ (maximalIdeal R).comap (algebraMap ℤ R) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change algebraMap ℤ R _ ∈ maximalIdeal R
        simpa))
    have eq := (inferInstance : (primeIdeal p).IsMaximal).eq_of_le
      Ideal.IsPrime.ne_top' le
    rw [← notMem_maximalIdeal]
    change (a : ℤ) ∉ (maximalIdeal R).comap _
    rw [← eq]
    exact a.prop

instance : IsLocalization.Away (p : LocalInt p) ℚ := by
  refine .mk _ (by simp [(Fact.out : p.Prime).ne_zero]) (fun q => ?_) (fun _ _ h => ?_)
  · obtain ⟨n, b, hb, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd q.den_ne_zero p
      (Fact.out : p.Prime).ne_one
    obtain ⟨u, hu⟩ := (isUnit_natCast p b).mpr hb
    refine ⟨n, q.num * (↑u⁻¹ : LocalInt p), ?_⟩
    rw [map_mul, map_intCast, map_natCast]
    have unit : IsUnit (algebraMap (LocalInt p) ℚ u) := u.isUnit.map _
    apply unit.mul_right_cancel
    rw [mul_assoc (q.num : ℚ), ← map_mul, u.inv_mul, map_one, mul_one,
      hu, map_natCast, mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← he]
    exact q.mul_den_eq_num
  · rw [IsFractionRing.injective (LocalInt p) ℚ h]
    exact ⟨0, rfl⟩

lemma norm_le_one (a : LocalInt p) : ‖((algebraMap (LocalInt p) ℚ a) : ℚ_[p])‖ ≤ 1 := by
  let f := lift p ℤ_[p]
    (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)
  have := RingHom.congr_fun (Subsingleton.elim
    ((algebraMap ℚ ℚ_[p]).comp (algebraMap (LocalInt p) ℚ))
    ((algebraMap ℤ_[p] ℚ_[p]).comp f)) a
  simp only [RingHom.comp_apply, eq_ratCast] at this
  rw [this]
  exact (f a).prop

lemma not_dvd_den (q : ℚ) (h : ‖(q : ℚ_[p])‖ ≤ 1) : ¬ p ∣ q.den := by
  simpa only [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
    Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)] using PadicInt.isUnit_den q h

lemma mem_subalg (q : ℚ) : q ∈ subalg p ↔ ¬ p ∣ q.den := by
  refine ⟨fun h => not_dvd_den p q (norm_le_one p ⟨q, h⟩), fun h => ?_⟩
  obtain ⟨u, hu⟩ := (isUnit_natCast p q.den).mpr h
  let v : LocalInt p := q.num * ↑u⁻¹
  have e : algebraMap (LocalInt p) ℚ v = q := by
    apply (u.isUnit.map (algebraMap (LocalInt p) ℚ)).mul_right_cancel
    have hmul : v * ↑u = q.num := by
      unfold v
      rw [mul_assoc, u.inv_mul, mul_one]
    rw [← map_mul, hmul, hu, map_natCast, map_intCast, q.mul_den_eq_num]
  exact e ▸ v.prop

lemma mem_iff_norm (q : ℚ) : q ∈ subalg p ↔ ‖(q : ℚ_[p])‖ ≤ 1 :=
  ⟨fun h => norm_le_one p ⟨q, h⟩, fun h => (mem_subalg p q).mpr (not_dvd_den p q h)⟩

end LocalInt

end OAI.NumberTheory.Transcendence.PeriodRelations
