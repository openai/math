module

public import OAI.ArithmeticGeometry.Langlands.Adic.AdicRegular
public import Mathlib.RingTheory.WittVector.Complete

/-!
# Regular elements and reduction mod p for maps out of perfect Witt rings
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands

open WittVector

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

local notation "A" => WittVector p R

lemma p_dvd (x : A) : (p : A) ∣ x ↔ constantCoeff x = 0 := by
  rw [← Ideal.mem_span_singleton]
  exact mem_span_p_iff_coeff_zero_eq_zero x

lemma p_dvd_sub (x : A) : (p : A) ∣ x - teichmuller p (x.coeff 0) := by
  rw [p_dvd, map_sub, sub_eq_zero]
  exact (teichmuller_coeff_zero p _).symm

lemma regularPair {ξ : A} (h : IsRegular (ξ.coeff 0)) :
    Adic.RegularPair (p : A) ξ where
  regular := by
    rw [Commute.isRegular_iff (fun _ => mul_comm ..), isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact eq_zero_of_p_mul_eq_zero x ((mul_comm _ _).trans hx)
  dvd_of_mul x := by
    rw [p_dvd, map_mul, p_dvd]
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp h.left _

lemma regular_of_coeff {ξ : A} (h : IsRegular (ξ.coeff 0)) : IsRegular ξ :=
  (regularPair h).swap.regular

variable {O : Type*} [CommRing O] (f : WittVector p R →+* O)

/-- Kernel generator test using only the first Witt component of elements
in the kernel. -/
lemma map_eq_zero_of_coeff {ξ : A} (hξ : f ξ = 0) (hr : IsRegular (ξ.coeff 0))
    (hp : IsRegular (p : O))
    (hf : ∀ x, f x = 0 → ξ.coeff 0 ∣ x.coeff 0)
    (x) : f x = 0 ↔ ξ ∣ x := by
  refine ⟨fun hx => (regularPair hr).dvd_of_approx x (fun n => ?_), ?_⟩
  · induction n generalizing x with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := hf x hx
      let t := teichmuller p c
      have : (p : A) ∣ x - ξ * t := by
        rw [p_dvd, map_sub, sub_eq_zero, map_mul,
          show constantCoeff t = c from teichmuller_coeff_zero p c]
        exact hc
      obtain ⟨y, hy⟩ := this
      have he : f y = 0 := by
        have e := congrArg f hy
        rw [map_sub, hx, map_mul, hξ, zero_mul, sub_self, map_mul, map_natCast] at e
        exact isLeftRegular_iff_right_eq_zero_of_mul.mp hp.left _ e.symm
      obtain ⟨z, hz⟩ := ih y he
      refine ⟨t + p * z, ?_⟩
      rw [mul_add, ← sub_sub, hy, mul_left_comm ξ, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hz
  · rintro ⟨y, rfl⟩
    rw [map_mul, hξ, zero_mul]

lemma p_dvd_sub_map (x : A) :
    (p : O) ∣ f x - f (teichmuller p (x.coeff 0)) := by
  rw [← map_sub, ← map_natCast f]
  exact map_dvd f (p_dvd_sub x)

local notation "I" => Ideal.span {(p : O)}

/-- The reduction mod p of a map out of W(R). -/
def modP : R →+* O ⧸ I where
  toFun a := Ideal.Quotient.mk I (f (teichmuller p a))
  map_one' := by rw [map_one, map_one, map_one]
  map_zero' := by rw [teichmuller_zero, map_zero, map_zero]
  map_mul' a b := by rw [map_mul, map_mul, map_mul]
  map_add' a b := by
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← map_natCast f, ← map_add, ← map_sub]
    apply map_dvd
    rw [p_dvd, map_sub, sub_eq_zero, map_add constantCoeff]
    simp

lemma modP_apply (a) :
    modP f a = Ideal.Quotient.mk I (f (teichmuller p a)) := by rfl

lemma modP_coeff (x : A) :
    modP f (x.coeff 0) = Ideal.Quotient.mk I (f x) := by
  symm
  rw [modP_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact p_dvd_sub_map f x

lemma modP_surjective (hf : Function.Surjective f) : Function.Surjective (modP f) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x.coeff 0, modP_coeff f x⟩

lemma modP_eq_zero (a) :
    modP f a = 0 ↔ (p : O) ∣ f (teichmuller p a) := by
  rw [modP_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end OAI.NumberTheory.Langlands.Witt
