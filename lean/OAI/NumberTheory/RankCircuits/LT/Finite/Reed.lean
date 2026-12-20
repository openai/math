module
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

public import OAI.NumberTheory.RankCircuits.LT.Finite.Reel
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp

public section

namespace OAI.NumberTheory.RankCircuits.LT

variable {R : Type*} [Ring R] [Algebra ℂ R]
variable {M : Type*} [AddCommGroup M]

/-- Iwahori cocenter reel.

`e`, `f` averaging idempotents at spherical, IW level.
`t`, `u` normalized operators.
`d`, `w`, `s` diagonal translation, IW normalizer, Weyl element.
-/
theorem cocenter_reed (τ : R →+ M) (e f t u z d w s : R) (r q : ℂ)
    (hr : r ≠ 0) (sq : r^2 = q)
    (hz : ∀ x, Commute z x)
    (ee : e * e = e) (ef : e * f = e) (fe : f * e = e) (ff : f * f = f)
    (fw : Commute f w) (ww : w * w = z) (sw : s * w = d)
    (es : e * s = e)
    (ut : u = r • (f * d * f))
    (tt : t = (r + r⁻¹) • (e * d * e))
    (cosets : (q + 1) • e = f + q • (f * s * f))
    (cyce : ∀ x, τ (e * x) = τ (x * e))
    (cycu : ∀ x, τ (u * x) = τ (x * u))
    (k n : ℕ) :
    τ ((u ^ (k*(n+2)) - q⁻¹^k • (z^k * u^(k*n))) * f) =
      τ ((adams (k*(n+2)) t z - q⁻¹^k • (z^k * adams (k*n) t z)) * e) := by
  have q0 : q ≠ 0 := sq ▸ pow_ne_zero _ hr
  let b := algebraMap ℂ R q⁻¹
  have br (x : R) : b * x = q⁻¹ • x := (Algebra.smul_def ..).symm
  have ar : (1 + b) * e = (q⁻¹ + 1) • e := by rw [add_mul, one_mul, br, add_smul, one_smul, add_comm]
  have zr (x : R) : q⁻¹^k • (z^k * x) = (z*b)^k * x := by
    rw [(hz b).eq, (hz b).symm.mul_pow, Algebra.smul_def, map_pow, mul_assoc]
  have uf : u * f = u := by rw [ut, smul_mul_assoc, mul_assoc, ff]
  rw [show k*(n+2) = k*n+2*k by rw [mul_add, mul_comm k 2], zr, zr]
  refine cocenter_reel _ _ _ _ _ _ _ hz (Algebra.commutes q⁻¹) ee ef uf ?_ ?_ cyce cycu _ _
  · rw [ar, ut, tt, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc _ e e, ee,
      mul_smul_comm, smul_mul_assoc, smul_smul,
      show (q⁻¹ + 1) * r = r + r⁻¹ by rw [← sq]; field_simp; ring,
      ← mul_assoc e, ← mul_assoc e, ef, mul_assoc _ f, fe]
  let a := (1+b)*e
  let h := f*s*f
  have ah : a - b*f = h := by
    unfold a
    rw [ar, br, show q⁻¹+1 = q⁻¹*(q+1) by field_simp; ring,
      ← smul_smul, cosets, ← smul_sub, add_sub_cancel_left, inv_smul_smul₀ q0]
  have uh : u = r • (h * w) := by
    unfold h
    rw [ut, mul_assoc _ f, fw.eq, ← mul_assoc, mul_assoc f s w, sw]
  have aa : a*h = a := by
    unfold h a
    rw [mul_assoc, ← mul_assoc e, ← mul_assoc e, ef, es, ef]
  have step : a*u-u = r⁻¹ • (f*w) := by
    rw [uh, mul_smul_comm, ← mul_assoc, aa, ← smul_sub, ← sub_mul,
      sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp ah), br, smul_mul_assoc, smul_smul,
      show r*q⁻¹ = r⁻¹ by rw [← sq]; field_simp]
  change u * u - z * b * f = u * a * u - z * a
  symm
  rw [sub_eq_sub_iff_sub_eq_sub, mul_assoc, ← mul_sub, step, mul_smul_comm,
    ← mul_assoc u, uf, uh, smul_mul_assoc, inv_smul_smul₀ hr, mul_assoc, ww,
    mul_assoc z, ← mul_sub, ah, (hz h).eq]

end OAI.NumberTheory.RankCircuits.LT
