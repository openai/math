module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryAction

/-!
# Two-wire matrices, SU(1,1) algebra

Compare in particular Island.Rotor in IteratedPeriods for some
related SU(1,1) calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open scoped ComplexConjugate
open Matrix

lemma det_bool {R : Type*} [CommRing R] (g : Matrix Bool Bool R) :
    g.det = g false false * g true true - g false true * g true false := by
  rw [← det_submatrix_equiv_self finTwoEquiv g, det_fin_two]
  rfl

lemma two_det (a b c d : ℂ) :
    (twoByTwo a b c d).det = a * d - b * c := det_bool _

lemma two_self (g : Two) :
    twoByTwo (g false false) (g false true) (g true false) (g true true) = g := by
  ext (_|_) (_|_) <;> rfl

lemma two_mul (a b c d p q r s : ℂ) :
    twoByTwo a b c d * twoByTwo p q r s =
      twoByTwo (a*p+b*r) (a*q+b*s) (c*p+d*r) (c*q+d*s) := by
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo, mul_apply, add_comm]

lemma two_star (a b c d : ℂ) :
    star (twoByTwo a b c d) = twoByTwo (conj a) (conj c) (conj b) (conj d) := by
  ext (_|_) (_|_) <;> rfl

lemma two_one : twoByTwo 1 0 0 1 = 1 := by ext (_|_) (_|_) <;> rfl

lemma two_inj (a b c d p q r s : ℂ) :
    twoByTwo a b c d = twoByTwo p q r s ↔ a = p ∧ b = q ∧ c = r ∧ d = s := by
  rw [← Matrix.ext_iff]
  simp [twoByTwo, and_assoc]

lemma two_inv_det_one (a b c d : ℂ) (h : (twoByTwo a b c d).det = 1) :
    (twoByTwo a b c d)⁻¹ = twoByTwo d (-b) (-c) a := by
  apply inv_eq_right_inv
  rw [two_mul, ← two_one, two_inj]
  rw [two_det] at h
  refine ⟨?_, by ring, by ring, ?_⟩ <;> linear_combination h

lemma signature_eq : signature = twoByTwo 1 0 0 (-1) := by ext (_|_) (_|_) <;> rfl

theorem special_iff (g : Two) :
    g ∈ special ↔ g.det = 1 ∧ star g * signature * g = signature := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro h
  have hg : IsUnit g.det := h.symm ▸ isUnit_one
  have iff : star g * signature * g = signature ↔ star g * signature = signature * g⁻¹ :=
    ⟨fun e => by
      have e' := congrArg (· * g⁻¹) e
      rwa [mul_assoc, mul_nonsing_inv _ hg, mul_one] at e',
      fun e => by rw [e, mul_assoc, nonsing_inv_mul _ hg, mul_one]⟩
  rw [iff]
  conv_rhs => rw [← two_self g]
  rw [two_inv_det_one _ _ _ _ (by rwa [two_self]), two_star,
    signature_eq, two_mul, two_mul, two_inj]
  simp
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,by simp [b],b.symm,by simp [a]⟩,
    fun ⟨a,_,b,_⟩ => ⟨a.symm,b.symm⟩⟩

lemma special_one : 1 ∈ special := (special_iff _).mpr (by simp)

variable {g h : Two}

lemma special_det (hg : g ∈ special) : g.det ≠ 0 := by rw [hg.1]; simp

lemma special_mul (hg : g ∈ special) (hh : h ∈ special) : g * h ∈ special := by
  rw [special_iff] at *
  refine ⟨by rw [det_mul, hg.1, hh.1, mul_one], ?_⟩
  rw [star_mul, mul_assoc (star h), ← mul_assoc _ g, mul_assoc (star h), hg.2, hh.2]

lemma special_inv (hg : g ∈ special) : g⁻¹ ∈ special := by
  refine ⟨by simp [det_nonsing_inv, hg.1], ?_⟩
  rw [← two_self g, two_inv_det_one _ _ _ _ (by rw [two_self]; exact hg.1)]
  simp [twoByTwo,hg.2.1,hg.2.2]

lemma two_special (a b : ℂ) :
    twoByTwo a b (conj b) (conj a) ∈ special ↔ ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := by
  simp [special, two_det, Complex.mul_conj, ← Complex.ofReal_sub, Complex.sq_norm]
  exact fun _ => ⟨rfl,rfl⟩

lemma special_coord (hg : g ∈ special) :
    twoByTwo (g false false) (g false true) (conj (g false true)) (conj (g false false)) = g ∧
      ‖g false false‖ ^ 2 - ‖g false true‖ ^ 2 = 1 := by
  rw [← two_special, ← hg.2.1, ← hg.2.2, two_self]
  exact ⟨rfl,hg⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
