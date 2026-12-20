module
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.RankCircuits.EC.Curve

/-! Good primes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) {p : Nat.Primes}

lemma disc_ne : discriminant E.a E.b ≠ 0 := mul_ne_zero (by decide : (-16:ℤ) ≠ 0) E.disc

namespace Good

variable {E}

lemma not_dvd (h : E.Good p) : ¬(p.val:ℤ) ∣ discriminant E.a E.b := by
  have pr : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.prop
  intro d
  have e : (p.val:ℤ) ∣ (2:ℤ)^4 := dvd_neg.mp ((pr.dvd_or_dvd d).resolve_right h.2)
  have n := Int.le_of_dvd (by decide : (0:ℤ) < 2) (pr.dvd_of_dvd_pow e)
  have := h.1
  omega

lemma unit (h : E.Good p) (e : ℂ ≃+* Cp p) :
    (World.fin e).v (discriminant E.a E.b) = 1 := (World.v_int_unit ..).mpr h.not_dvd

lemma smooth (h : E.Good p) (F : Type*) [Field F] [CharP F p.val] :
    Smooth E.a E.b F :=
  mt (CharP.intCast_eq_zero_iff F p.val _).mp h.not_dvd

end Good
end OAI.NumberTheory.RankCircuits.EC.Model
