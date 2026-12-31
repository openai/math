module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import Mathlib.Algebra.Algebra.Basic

/-!
# Locally split lattice classes

Paper 4 string API. For `A → R`, lattice classes are cosets (quotient on right), i.e.
frames over `R` up to change-of-basis by frames over `A`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

section
variable (n : ℕ) (E A R : Type) [CommRing A] [CommRing R] [Algebra A R]

/-- Right quotient setoid on frames. -/
def Coset.setoid : Setoid (Gauge n E R) where
  r x y := ∃ a, x * Gauge.map (algebraMap A R) a = y
  iseqv := {
    refl := fun x => ⟨1, by rw [map_one, mul_one]⟩
    symm := by
      rintro _ _ ⟨a, rfl⟩
      exact ⟨a⁻¹, by rw [map_inv, mul_inv_cancel_right]⟩
    trans := by
      rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * b, by rw [map_mul, mul_assoc]⟩
  }

/-- Free lattices described by frame classes. -/
def Coset : Type :=
  Quotient (Coset.setoid n E A R)

end

namespace Coset

variable {n : ℕ} {E E' A R B S : Type}
  [CommRing A] [CommRing R] [Algebra A R]
  [CommRing B] [CommRing S] [Algebra B S]

/-- Class of a frame. -/
def mk (A : Type) [CommRing A] [Algebra A R] (x : Gauge n E R) : Coset n E A R :=
  Quotient.mk _ x

lemma mk_surjective : Function.Surjective (mk A : Gauge n E R → _) :=
  Quotient.mk_surjective

lemma mk_eq_mk {x y : Gauge n E R} :
    mk A x = mk A y ↔ ∃ a, x * Gauge.map (algebraMap A R) a = y :=
  Quotient.eq

@[simp] lemma mk_mul_map (x : Gauge n E R) (a : Gauge n E A) :
    mk A (x * Gauge.map (algebraMap A R) a) = mk A x :=
  (mk_eq_mk.mpr ⟨a, rfl⟩).symm

@[simp] lemma mk_map (a : Gauge n E A) :
    mk A (Gauge.map (algebraMap A R) a) = mk A 1 := by
  simpa only [one_mul] using mk_mul_map (R := R) 1 a

@[elab_as_elim, cases_eliminator]
theorem inductionOn {motive : Coset n E A R → Prop}
    (c : Coset n E A R) (mk : ∀ x, motive (mk A x)) : motive c :=
  Quotient.inductionOn c mk

def lift {β : Sort*} (f : Gauge n E R → β)
    (h : ∀ x a, f (x * Gauge.map (algebraMap A R) a) = f x) :
    Coset n E A R → β :=
  Quotient.lift f (by rintro x _ ⟨a, rfl⟩; exact (h x a).symm)

@[simp] lemma lift_mk {β : Sort*} (f : Gauge n E R → β) h x :
    lift f h (mk A x) = f x := rfl

instance : SMul (Gauge n E R) (Coset n E A R) where
  smul g := lift (fun x => mk A (g * x)) fun x a =>
    by rw [← mul_assoc, mk_mul_map]

lemma smul_mk (g x : Gauge n E R) :
    g • mk A x = mk A (g * x) := rfl

instance : MulAction (Gauge n E R) (Coset n E A R) where
  one_smul := by intro L; cases L; rw [smul_mk, one_mul]
  mul_smul := by intro g h L; cases L; rw [smul_mk, smul_mk, smul_mk, mul_assoc]

section Map

variable (s : E ≃ E') (f : A →+* B) (g : R →+* S)
  (h : ∀ a, g (algebraMap A R a) = algebraMap B S (f a))

include h in
lemma shiftMap_map (a : Gauge n E A) :
    Gauge.shiftMap s g (Gauge.map (algebraMap A R) a) =
    Gauge.map (algebraMap B S) (Gauge.shiftMap s f a) := by
  funext e
  exact Units.ext (Matrix.ext fun i j => h _)

/-- Base change of a lattice, varying factors. -/
def shiftMap : Coset n E A R → Coset n E' B S :=
  lift (fun x => mk B (Gauge.shiftMap s g x)) fun x a =>
    by rw [map_mul, shiftMap_map s f g h, mk_mul_map]

lemma shiftMap_mk (x : Gauge n E R) :
    shiftMap s f g h (mk A x) = mk B (Gauge.shiftMap s g x) := rfl

lemma shiftMap_smul (x : Gauge n E R) (L : Coset n E A R) :
    shiftMap s f g h (x • L) = Gauge.shiftMap s g x • shiftMap s f g h L := by
  cases L
  rw [smul_mk, shiftMap_mk, shiftMap_mk, smul_mk, map_mul]

/-- Base change of a lattice. -/
abbrev map : Coset n E A R → Coset n E B S :=
  shiftMap (Equiv.refl E) f g h

lemma map_mk (x : Gauge n E R) :
    map f g h (mk A x) = mk B (Gauge.map g x) := rfl

lemma map_smul (x : Gauge n E R) (L : Coset n E A R) :
    map f g h (x • L) = Gauge.map g x • map f g h L :=
  shiftMap_smul ..

end Map

end Coset
end OAI.NumberTheory.Langlands.LatticeModifications
