module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet

/-!
# Registers for wire calculus, arbitrary prime digit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

export OAI.NumberTheory.Transcendence.Schanuel (width width_nonneg width_subsingleton width_congr
  byKey byKey_apply byKey_symm_apply shear shear_neg shear_apply shear_symm_apply)

class Digit where
  val : ℕ
  prime : val.Prime

variable [Digit]

instance : Fact Digit.val.Prime := ⟨Digit.prime⟩

/-- Finite set of cardinality a power of the digit prime. -/
class Alphabet (X : Type) : Prop where
  card : ∃ n : ℕ, Nat.card X = Digit.val ^ n

variable {X Y Z : Type}

lemma Alphabet.card_pos (X : Type) [Alphabet X] : 0 < Nat.card X := by
  obtain ⟨n, h⟩ := Alphabet.card (X := X)
  rw [h]
  exact pow_pos Digit.prime.pos _

scoped instance (priority := low) Alphabet.finite [Alphabet X] : Finite X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).2

scoped instance (priority := low) Alphabet.nonempty [Alphabet X] : Nonempty X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).1

namespace Alphabet

theorem of_dvd [Alphabet Y] (d : Nat.card X ∣ Nat.card Y) : Alphabet X := by
  obtain ⟨n, h⟩ := card (X := Y)
  rw [h] at d
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Digit.prime).mp d
  exact ⟨k, hk⟩

theorem of_equiv [Alphabet X] (e : X ≃ Y) : Alphabet Y :=
  of_dvd (Nat.card_congr e.symm).dvd

theorem of_subsingleton [Nonempty X] [Subsingleton X] : Alphabet X :=
  ⟨0, by rw [pow_zero, Nat.card_unique]⟩

instance : Alphabet Unit := of_subsingleton

instance (n : ℕ) : Alphabet (Fin (Digit.val^n)) := ⟨n, Nat.card_fin _⟩

instance : Alphabet (Fin Digit.val) := ⟨1, by simp⟩

instance (n : ℕ) : Alphabet (ZMod (Digit.val^n)) := ⟨n, Nat.card_zmod _⟩

instance : Alphabet (ZMod Digit.val) := ⟨1, by simp⟩

instance [Alphabet X] [Alphabet Y] : Alphabet (X × Y) := by
  obtain ⟨n, h⟩ := card (X := X)
  obtain ⟨m, i⟩ := card (X := Y)
  exact ⟨n + m, by rw [pow_add, Nat.card_prod, h, i]⟩

instance {Y : X → Type} [Finite X] [∀ x, Alphabet (Y x)] :
    Alphabet ((x : X) → Y x) := by
  cases nonempty_fintype X
  choose n h using fun x => card (X := Y x)
  exact ⟨_, by rw [Nat.card_pi]; simp_rw [h]; exact Finset.prod_pow_eq_pow_sum _ _ _⟩

instance [Alphabet X] [AddGroup X] (s : AddSubgroup X) : Alphabet s :=
  of_dvd s.card_addSubgroup_dvd_card

instance [Alphabet X] [AddGroup X] (s : AddSubgroup X) : Alphabet (X ⧸ s) :=
  of_dvd s.card_quotient_dvd_card

end Alphabet

@[simp] lemma width_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    width (X × Y) = width X + width Y := by
  simp only [width, Nat.card_prod, Nat.cast_mul]
  have := Alphabet.card_pos X
  have := Alphabet.card_pos Y
  exact Real.log_mul (by positivity) (by positivity)

end OAI.NumberTheory.Transcendence.PeriodBounds
