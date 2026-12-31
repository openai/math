module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Residue
public import Mathlib.Data.Matrix.Mul

/-!
# Chamber pitch recurrence interface

The arithmetic budgets, contraction values `C`, recurrence
coefficients (powers of `B`), and the identities realizing them
on real vectors α and β (`Play`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

variable {E : Type} [Field E] [NumberField E]

def pitchPeriod (n : ℕ) (v : FinPlace E) (k : ℕ) : ℕ :=
  Nat.card (Matrix (Fin n) (Fin n) (ResRing v.Comp k))ˣ

lemma pitchPeriod_pos (n : ℕ) (v : FinPlace E) (k : ℕ) : 0 < pitchPeriod n v k :=
  Nat.card_pos

structure PitchKit (n : ℕ) (good : Nat.Primes → Prop) (v : FinPlace E) (k : ℕ) where
  s : ℕ
  s_pos : 0 < s
  A : ℕ
  A_pos : 0 < A
  B : Nat.Primes → (Matrix (Fin n) (Fin n) (PitchLocal v))ˣ
  C : Nat.Primes → ℤ → PitchLocal v
  c : Nat.Primes → ℤ → ResRing v.Comp k
  bound_B {p} : good p → ∀ (l : ℤ) i j, PitchBound A p l ((B p ^ l).val i j : E)
  bound_C {p} : good p → ∀ (l : ℤ), PitchBound A p l (C p l : E)
  reduce_C {p} : good p → ∀ l, reduction v k (C p l) = c p l
  period_c {p} : good p → ∀ l, c p (l + pitchPeriod n v k) = c p l
  even_c {p} : good p → ∀ l, c p (-l) = c p l
  zero_c {p} : good p → c p 0 = n

namespace PitchKit

variable {n : ℕ} {good : Nat.Primes → Prop} {v : FinPlace E} {k : ℕ}
    (P : PitchKit n good v k)

/-- The physical realization on real vectors. Use with G the split
time group, steps over a given prime having compact part conjugate
to the corresponding pitch generator and time log p. -/
structure Play {r : ℕ} {G : Type} [Group G] (e : E →+* ℝ)
    (α β : G → Fin r → ℝ) (Step : Nat.Primes → G → Prop) : Prop where
  contract {p h} : good p → Step p h → ∀ (z : G) (l : ℤ),
    α z ⬝ᵥ β (z * h ^ l) = e (P.C p l)
  row {p h} : good p → Step p h → ∀ (z : G) (l : ℤ) (i : Fin n),
    α (z * h ^ (-(l + i.val))) =
      ∑ j, e ((P.B p ^ l).val i j) • α (z * h ^ (-(j.val : ℤ)))
  col {p h} : good p → Step p h → ∀ (z : G) (l : ℤ) (i : Fin n),
    β (z * h ^ (l + i.val)) =
      ∑ j, e ((P.B p ^ l).val i j) • β (z * h ^ (j.val : ℤ))

end PitchKit


lemma reduction_pow_one {n : ℕ} {v : FinPlace E} (k : ℕ)
    (B : (Matrix (Fin n) (Fin n) (PitchLocal v))ˣ)
    {l : ℤ} (hl : (pitchPeriod n v k : ℤ) ∣ l) :
    (reduction v k).mapMatrix (B ^ l).val = 1 := by
  let f := Units.map ((reduction v k).mapMatrix (m := Fin n)).toMonoidHom
  have hf : f (B ^ l) = 1 := by
    obtain ⟨j,rfl⟩ := hl
    rw [map_zpow, zpow_mul, zpow_natCast, pitchPeriod, pow_card_eq_one', one_zpow]
  exact congrArg Units.val hf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
