module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Algebra.Hom

/-!
# Augmented local algebras
-/

@[expose] public section
noncomputable section

namespace SAV

/-- A local ℂ-algebra with residue field ℂ. -/
class Aug (R : Type*) [CommRing R] [Algebra ℂ R] where
  /-- The residue homomorphism. -/
  res : R →ₐ[ℂ] ℂ
  /-- Residue detects units. -/
  unit : ∀ {x}, res x ≠ 0 → IsUnit x

namespace Aug

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance : Aug ℂ where
  res := .id ℂ ℂ
  unit := isUnit_iff_ne_zero.mpr

@[simp] lemma res_complex (x : ℂ) : res x = x := rfl

lemma isUnit_iff (x : R) : IsUnit x ↔ res x ≠ 0 :=
  ⟨fun h => (h.map res).ne_zero, fun h => unit h⟩

lemma apply_eq_res (f : R →ₐ[ℂ] ℂ) (x : R) : f x = res x := by
  by_contra h
  have h' : IsUnit (algebraMap ℂ R (f x) - x) :=
    unit (by simpa [sub_eq_zero] using h)
  exact (h'.map f).ne_zero (by simp)

@[simp] lemma res_map (f : R →ₐ[ℂ] S) (x : R) : res (f x) = res x :=
  apply_eq_res (res.comp f) x

lemma isUnit_map_iff (f : R →ₐ[ℂ] S) (x : R) : IsUnit (f x) ↔ IsUnit x := by
  rw [isUnit_iff, isUnit_iff, res_map]

omit [Algebra ℂ R] [Aug R] [Algebra ℂ S] [Aug S] in
lemma map_inverse_of (f : R →+* S) (x : R) (h : IsUnit (f x) → IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (u.map f.toMonoidHom)).symm
  · rw [Ring.inverse_non_unit _ hx, map_zero, Ring.inverse_non_unit _ (mt h hx)]

lemma map_inverse (f : R →ₐ[ℂ] S) (x : R) :
    f (Ring.inverse x) = Ring.inverse (f x) :=
  map_inverse_of f.toRingHom x (isUnit_map_iff f x).mp

@[simp] lemma res_inverse (x : R) : res (Ring.inverse x) = (res x)⁻¹ := by
  rw [map_inverse, Ring.inverse_eq_inv]

end Aug
end SAV
