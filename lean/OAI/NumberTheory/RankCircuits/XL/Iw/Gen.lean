module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable (p : Primes)

/-- Third root subgroup (conjugate upper triangular). -/
def third (t : ℤ_[p]) : GL2 ℤ_[p] :=
  ⟨1+t, t, -t, 1-t, by ring_nf; exact isUnit_one⟩

/-- One-parameter subgroups, scaled by `p²`. -/
def ray (i : Fin 3) (x : ℤ_[p]) : GL2 ℤ_[p] :=
  let t := (p.val : ℤ_[p]) ^ 2 * x
  ![GL2.upper t, GL2.lower t, third p t] i

/-- Our generators. -/
def gen (i : Fin 3) : GL2 ℤ_[p] := ray p i 1

/-- Ordered powers coordinates. -/
def genpow (v : Fin 3 → ℕ) : GL2 ℤ_[p] :=
  gen p 0 ^ v 0 * gen p 1 ^ v 1 * gen p 2 ^ v 2

@[simp] lemma ray_zero (i) : ray p i 0 = 1 := by
  fin_cases i
  · simp [ray]
  · simp [ray]
  · ext <;> simp [ray, third]

lemma third_add (t u : ℤ_[p]) : third p (t + u) = third p t * third p u := by
  ext <;> simp [third] <;> ring

lemma ray_add (i) (x y : ℤ_[p]) : ray p i (x+y) = ray p i x * ray p i y := by
  fin_cases i <;> simp [ray, mul_add, GL2.upper_add, GL2.lower_add, third_add]

lemma gen_pow (i) (n : ℕ) : gen p i ^ n = ray p i n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, ray_add]; rfl

/-- Span an additional central direction. -/
def iris (s : ℤ_[p]) : ℤ_[p]ˣ :=
  (show IsUnit (1 + (p.val : ℤ_[p]) ^ 2 * s) from
    (padic_isUnit p _).mpr (by simp)).unit

@[simp] lemma iris_val (s) : (iris p s : ℤ_[p]) = 1 + (p.val : ℤ_[p]) ^ 2 * s := rfl

@[simp] lemma iris_zero : iris p 0 = 1 := Units.ext (by simp)

/-- Coordinates on the congruence subgroup. -/
def prism (v : Fin 4 → ℤ_[p]) : GL2 ℤ_[p] :=
  ray p 0 (v 0) * ray p 1 (v 1) * ray p 2 (v 2) * GL2.scalar (iris p (v 3))

@[simp] lemma prism_zero : prism p 0 = 1 := by simp [prism]

lemma prism_eq_genpow (v : Fin 4 → ℤ_[p]) (w : Fin 3 → ℕ)
    (h : ∀ i : Fin 3, v i.castSucc = w i) :
    prism p v = genpow p w * GL2.scalar (iris p (v 3)) := by
  simp only [prism, genpow, gen_pow, ← h]; rfl

end OAI.NumberTheory.RankCircuits.XL.Iw
