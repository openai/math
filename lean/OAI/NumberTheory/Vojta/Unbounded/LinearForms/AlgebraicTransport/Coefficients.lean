module

public import OAI.NumberTheory.ABC.Witt.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.WittVector.Compare

/-!
# Facts for changing coefficients

* Every truncated Witt vector over the prime field has an integer lift.
* Any reductions of the ring of integers to these Witt rings take a
  fixed nonzero algebraic integer to a unit, at all large enough primes.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Witt Filter NumberField

/-- Over the prime field, Witt vectors have integral representatives. -/
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩

variable {K : Type*} [Field K]

/-- Any fixed nonzero algebraic integer reduces to a nonzero element
at all sufficiently large primes. -/
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

/-- Witt images of a nonzero algebraic integer are eventually units. -/
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
