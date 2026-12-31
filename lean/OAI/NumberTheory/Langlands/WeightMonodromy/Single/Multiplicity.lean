module

public import OAI.NumberTheory.Langlands.Jordan.Nullity

/-!
# Semisimplicity from a bound on the root multiplicity in minpoly
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open Polynomial Module Jordan

public theorem semisimpleAt {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A : End k V) (x : k)
    (h : (minpoly k A).rootMultiplicity x ≤ 1) : SemisimpleAt A x := by
  let T := A - x • (1 : End k V)
  have e : aeval A (X - C x) = T := by
    simp [T, Algebra.algebraMap_eq_smul_one]
  obtain ⟨q,eq,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k A)
    (minpoly.ne_zero (IsIntegral.of_finite _ _)) x
  have d : minpoly k A ∣ q * (X - C x) := calc
    _ = _ := eq
    _ ∣ (X - C x)^1 * q := mul_dvd_mul_right (pow_dvd_pow _ h) _
    _ = _ := by ring
  obtain ⟨g,d⟩ := d
  have z := congrArg (aeval A) d
  rw [map_mul, map_mul, minpoly.aeval, zero_mul,e] at z
  obtain ⟨a,b,eq⟩ := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hq
  have u := congrArg (aeval A) eq
  rw [map_add,map_mul,map_mul,e,map_one] at u
  rw [semisimpleAt_iff_sq]
  intro v hv
  change (T^2) v = 0 at hv
  have y := congrArg (fun f : End k V => (f * T) v) u
  change T v = 0
  simpa [add_mul,mul_assoc,← sq,z,hv] using y.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
