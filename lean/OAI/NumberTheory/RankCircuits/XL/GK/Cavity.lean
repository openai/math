module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)


variable {R : Type*} [CommRing R] {P f : R} {n : ℕ}

/-- f behaves like an nth power times a unit at P. -/
def Cavity (n : ℕ) (P f : R) : Prop :=
  ∃ a b c d : R, b ≠ 0 ∧ ¬ P ∣ c ∧ ¬ P ∣ d ∧ f * d * b^n = c * a^n

lemma Cavity.of_mul {s : R} (hP : Prime P) (hs : ¬ P ∣ s)
    (h : Cavity n P (f*s)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,b,c,s*d,hb,hc,hP.not_dvd_mul hs hd, by rw [← mul_assoc f, e]⟩

lemma Cavity.of_mul_pow [IsDomain R] {s : R} (hs : s ≠ 0)
    (h : Cavity n P (f*s^n)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,s*b,c,d,mul_ne_zero hs hb,hc,hd, by rw [mul_pow, ← e]; ac_rfl⟩

lemma Cavity.dvd_pow [IsDomain R] [WfDvdMonoid R] (h : Cavity n P f) (hP : Prime P)
    (hf : P ∣ f) : P^n ∣ f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  induction b using (wellFounded_dvdNotUnit (α := R)).induction generalizing a with
  | h b ih =>
    have ha : P ∣ a := by
      apply hP.dvd_of_dvd_pow
      exact (hP.dvd_or_dvd (e ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _)).resolve_left hc
    by_cases hb' : P ∣ b
    · obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb'
      have hn : b ≠ 0 := right_ne_zero_of_mul hb
      apply ih b ⟨hn,P,hP.not_isUnit,mul_comm _ _⟩ a hn
      rw [mul_comm P a, mul_comm P b, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel₀ (pow_ne_zero _ hP.ne_zero) e
    · apply hP.pow_dvd_of_dvd_mul_right _ hd
      apply hP.pow_dvd_of_dvd_mul_right n (b:=b^n) (mt hP.dvd_of_dvd_pow hb')
      rw [e]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ha _) _

variable {K : Type*} [Field K]

/-- In the embedded fraction field. -/
def fraction (i : R →+* K) (x : K) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ x * i b = i a

/-- Localization as subring of K. -/
def apart (i : R →+* K) (hP : Prime P) : Subring K where
  carrier := {x | ∃ a b, ¬ P ∣ b ∧ x * i b = i a}
  one_mem' := ⟨1,1,hP.not_dvd_one,one_mul _⟩
  zero_mem' := ⟨0,1,hP.not_dvd_one, by rw [zero_mul,map_zero]⟩
  neg_mem' := by
    rintro x ⟨a,b,h,e⟩
    exact ⟨-a,b,h, by rw [neg_mul,e,map_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
    exact ⟨a*c,b*d,hP.not_dvd_mul h k, by rw [map_mul,mul_mul_mul_comm,e,g,map_mul]⟩
  add_mem' := by
    rintro x y ⟨a,b,h,e⟩ ⟨c,d,k,g⟩
    exact ⟨a*d+c*b,b*d,hP.not_dvd_mul h k, by
      rw [map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,e,mul_comm (i b) (i d),
        ← mul_assoc,g]⟩

lemma fraction.apart_or_inv [IsDomain R] [WfDvdMonoid R] {i : R →+* K}
    (hi : Function.Injective i) (hP : Prime P)
    {x} (h : fraction i x) : x ∈ apart i hP ∨ x⁻¹ ∈ apart i hP := by
  by_cases hx : x = 0
  · exact .inl (hx.symm ▸ zero_mem _)
  obtain ⟨a,b,hb,e⟩ := h
  induction b using (wellFounded_dvdNotUnit (α := R)).induction generalizing a with
  | h b ih =>
    by_cases h : ¬ P ∣ b
    · exact .inl ⟨a,b,h,e⟩
    by_cases ha : ¬ P ∣ a
    · exact .inr ⟨b,a,ha, by rw [← e, inv_mul_cancel_left₀ hx]⟩
    obtain ⟨a,rfl⟩ := not_not.mp ha
    obtain ⟨b,rfl⟩ := not_not.mp h
    have hn : b ≠ 0 := right_ne_zero_of_mul hb
    apply ih b ⟨hn,P,hP.not_isUnit,mul_comm _ _⟩ a hn
    rw [map_mul,map_mul,mul_left_comm] at e
    exact mul_left_cancel₀ ((map_ne_zero_iff i hi).mpr hP.ne_zero) e

lemma cavity_apart {i : R →+* K} (hi : Function.Injective i) (hP : Prime P)
    {x y : K} (hx : fraction i x) (h : y ∈ apart i hP) (h' : y⁻¹ ∈ apart i hP)
    (hne : y ≠ 0) (e : i f = y * x^n) : Cavity n P f := by
  obtain ⟨a,b,hb,ex⟩ := hx
  obtain ⟨c,d,hd,ey⟩ := h
  obtain ⟨r,s,hs,ey'⟩ := h'
  have er : r*c = s*d := hi (by rw [map_mul,map_mul,← ey',← ey,mul_mul_mul_comm,
    inv_mul_cancel₀ hne,one_mul])
  refine ⟨a,b,c,d,hb,fun hc => hP.not_dvd_mul hs hd
    (er ▸ dvd_mul_of_dvd_right hc _),hd,hi ?_⟩
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,← ex,← ey,mul_pow,e]
  ac_rfl

/-- A valuation on T induced by P. -/
def apartVal [IsDomain R] [WfDvdMonoid R] {i : R →+* K}
    (hi : Function.Injective i) (hP : Prime P) {T : Type*} [Field T] {j : T →+* K}
    (h : ∀ x, fraction i (j x)) : ValuationSubring T where
  toSubring := (apart i hP).comap j
  mem_or_inv_mem' x := by
    change j x ∈ apart i hP ∨ j (x⁻¹) ∈ apart i hP
    rw [map_inv₀]
    exact (h x).apart_or_inv hi hP

end OAI.NumberTheory.RankCircuits.XL.GK
