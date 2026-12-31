module

public import OAI.RepresentationTheory.Langlands.SCusp.FilmLift

/-!
# Positive-depth filtration
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev GP (n K : Type) [DecidableEq n] [Fintype n] [Field K] := (M n K)ˣ

/-- Level-t element with given symbol. -/
def Leap (w : n → ℝ) (t : ℝ) (g : GP n K) (a : M n (resField K)) : Prop :=
  Film w w t (g.val - 1) a

namespace Leap

variable {w z : n → ℝ} {t : ℝ} {g h : GP n K} {a b : M n (resField K)}

lemma film (h : Leap w t g a) : Film w w t (g.val - 1) a := h

lemma one : Leap w t (1 : GP n K) 0 := by
  rw [Leap, Units.val_one, sub_self]
  exact Film.zero

lemma principal (h : Leap w t g a) (ht : 0 < t) :
    Film w w 0 g.val 1 := by
  simpa using (h.film.drop ht).add (Film.one (w := w) (K := K))

lemma mul (ht : 0 < t) (hg : Leap w t g a) (hh : Leap w t h b) :
    Leap w t (g*h) (a+b) := by
  have k := (hg.principal ht).mul hh.film
  rw [zero_add, one_mul, mul_sub, mul_one] at k
  simpa [Leap] using hg.film.add k

lemma inv (ht : 0 < t) (hg : Leap w t g a) : Leap w t g⁻¹ (-a) := by
  have hinv := Film.inv (u := 1) (hg.principal ht)
  simpa [Leap, mul_sub] using (hinv.mul hg.film).neg

lemma conj (hg : Leap w t g a) {u : GP n (resField K)} {s}
    (hh : Film z w s h.val u.val) :
    Leap z t (h * g * h⁻¹) (u.val * a * (u⁻¹).val) := by
  have k := (hh.mul hg.film).mul hh.inv
  rw [show s + t + -s = t by abel,mul_sub,mul_one,sub_mul,Units.mul_inv] at k
  exact k

lemma realize (ht : 0 < t) {A : M n K} (ha : Film w w t A a) :
    ∃ g : GP n K, g.val - 1 = A := by
  have k := Film.one.add (ha.drop ht)
  rw [add_zero] at k
  exact ⟨(k.unit isUnit_one).unit, add_sub_cancel_left ..⟩

lemma lift (ht : 0 < t) (ha : Ready w t a) :
    ∃ g : GP n K, Leap w t g a := by
  obtain ⟨A,hA,-⟩ := lift_ready ha
  obtain ⟨g,rfl⟩ := realize ht hA
  exact ⟨g,hA⟩

end Leap
end OAI.RepresentationTheory.Langlands.SCusp
