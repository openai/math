module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Single payments (principal quotients)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {a : A} {b : B}

structure Token (a : A) where
  Purse : Type
  [ring : CommRing Purse]
  pay : A →+* Purse
  surj : Function.Surjective pay
  ker (x) : pay x = 0 ↔ a ∣ x

attribute [instance] Token.ring

opaque coin (a : A) : Token a := {
  Purse := A ⧸ (Ideal.span {a})
  pay := Ideal.Quotient.mk _
  surj := Ideal.Quotient.mk_surjective
  ker := fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
}

namespace Token

def full (h : a = 0) : Token a where
  Purse := A
  pay := RingHom.id A
  surj := Function.surjective_id
  ker := fun _ => by simp [h]

variable (T : Token a)

lemma pay_eq (x y) : T.pay x = T.pay y ↔ a ∣ x - y := by
  rw [← T.ker, map_sub, sub_eq_zero]

@[simp] lemma cost : T.pay a = 0 := (T.ker a).mpr dvd_rfl

def lift (f : A →+* B) (h : f a = 0) : T.Purse →+* B :=
  T.pay.liftOfSurjective T.surj ⟨f, by
    rintro x hx
    rw [RingHom.mem_ker]
    simpa [h] using map_dvd f ((T.ker x).mp hx)⟩

@[simp]
lemma lift_pay (f : A →+* B) (h) (x) : T.lift f h (T.pay x) = f x :=
  T.pay.liftOfSurjective_comp_apply _ _ _

lemma ext {f g : T.Purse →+* B} (h : ∀ x, f (T.pay x) = g (T.pay x)) : f = g :=
  RingHom.ext (T.surj.forall.mpr h)

variable (U : Token b)

def map (f : A →+* B) (h : b ∣ f a) : T.Purse →+* U.Purse :=
  T.lift (U.pay.comp f) ((U.ker _).mpr h)

@[simp]
lemma map_pay (f : A →+* B) (h) (x) : T.map U f h (T.pay x) = U.pay (f x) := T.lift_pay ..

end Token

/-- Standard cut at precision k. -/
abbrev cut (p k : ℕ) (A : Type) [CommRing A] := coin ((p : A)^k)

variable (p k : ℕ)

def trim (f : A →+* B) : (cut p k A).Purse →+* (cut p k B).Purse :=
  (cut p k A).map (cut p k B) f (by simp)

@[simp] lemma trim_pay (f : A →+* B) (x) :
    trim p k f ((cut p k A).pay x) = (cut p k B).pay (f x) := Token.map_pay ..

lemma cut_pow : (p : (cut p k A).Purse)^k = 0 := by
  simpa only [map_pow, map_natCast] using (cut p k A).cost

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
