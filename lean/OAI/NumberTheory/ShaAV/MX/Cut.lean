module
public import OAI.NumberTheory.ShaFiniteness.Jets.Jet
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Truncation on the probe

Interface between power series on a formal path
and SF's truncated polynomials used for probe matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Jet

variable {R : Type*} [CommRing R]

/-- Quotient by `X^k`. -/
def psCut (k : ℕ) : PowerSeries R →ₐ[R] Jet k R where
  toFun f := trunc k (PowerSeries.trunc k f)
  map_add' := by simp
  map_zero' := by simp
  map_mul' f g := by
    rw [← map_mul, trunc_eq_iff]
    intro i
    rw [PowerSeries.coeff_trunc, if_pos i.isLt,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ i.isLt, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
  map_one' := by
    ext i
    simp [PowerSeries.coeff_trunc, PowerSeries.coeff_one]
  commutes' r := by
    ext i
    simp [PowerSeries.coeff_trunc, algebraMap_eq, PowerSeries.coeff_C]

variable {k : ℕ}

@[simp] lemma cf_psCut (i : Fin k) (f : PowerSeries R) :
    cf i (psCut k f) = PowerSeries.coeff i.val f := by
  simp [psCut, PowerSeries.coeff_trunc]

@[simp] lemma augmentation_psCut [NeZero k] (f : PowerSeries R) :
    augmentation k (psCut k f) = PowerSeries.constantCoeff f := by
  simp [augmentation_eq]

@[simp] lemma psCut_C (r : R) : psCut k (PowerSeries.C r) = con k r :=
  (psCut k).commutes r

@[simp] lemma psCut_X : psCut k PowerSeries.X = (ind : Jet k R) := by
  ext i; simp [PowerSeries.coeff_X]

@[simp] lemma psCut_coe (p : Polynomial R) : psCut k (p : PowerSeries R) = trunc k p := by
  ext i; simp

lemma psCut_eq_zero (f : PowerSeries R) :
    psCut k f = 0 ↔ PowerSeries.X ^ k ∣ f := by
  simp [Jet.ext_iff, Fin.forall_iff, PowerSeries.X_pow_dvd_iff]

end OAI.NumberTheory.ShaFiniteness.Jets.Jet
