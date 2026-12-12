module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

/-- Finite set of cardinality a power of two. (No structure, since all permutations
are allowed.) -/
class Alphabet (X : Type) : Prop where
  card : ∃ n : ℕ, Nat.card X = 2 ^ n

/-- Log-size, also squared speed of anchor. -/
def width (X : Type) : ℝ := Real.log (Nat.card X)

variable {X Y Z : Type}

lemma Alphabet.card_pos (X : Type) [Alphabet X] : 0 < Nat.card X := by
  obtain ⟨n, h⟩ := Alphabet.card (X := X)
  rw [h]
  positivity

scoped instance (priority := low) Alphabet.finite [Alphabet X] : Finite X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).2

scoped instance (priority := low) Alphabet.nonempty [Alphabet X] : Nonempty X :=
  (Nat.card_pos_iff.mp (Alphabet.card_pos X)).1

namespace Alphabet

theorem of_dvd [Alphabet Y] (d : Nat.card X ∣ Nat.card Y) : Alphabet X := by
  obtain ⟨n, h⟩ := card (X := Y)
  rw [h] at d
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  exact ⟨k, hk⟩

theorem of_equiv [Alphabet X] (e : X ≃ Y) : Alphabet Y :=
  of_dvd (Nat.card_congr e.symm).dvd

theorem of_subsingleton [Nonempty X] [Subsingleton X] : Alphabet X :=
  ⟨0, Nat.card_unique⟩

instance : Alphabet Unit := of_subsingleton

instance : Alphabet Bool := ⟨1, by simp⟩

instance (n : ℕ) : Alphabet (Fin (2^n)) := ⟨n, Nat.card_fin _⟩

instance : Alphabet (Fin 2) := inferInstanceAs (Alphabet (Fin (2^1)))

instance (n : ℕ) : Alphabet (ZMod (2^n)) := ⟨n, Nat.card_zmod _⟩

instance : Alphabet (ZMod 2) := inferInstanceAs (Alphabet (ZMod (2^1)))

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

lemma width_nonneg (X : Type) : 0 ≤ width X := by
  by_cases h : Nat.card X = 0
  · simp [width, h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)

lemma width_subsingleton (X : Type) [Nonempty X] [Subsingleton X] :
    width X = 0 := by simp [width, Nat.card_unique]

lemma width_congr (e : X ≃ Y) : width X = width Y := by
  simp [width, Nat.card_congr e]

@[simp] lemma width_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    width (X × Y) = width X + width Y := by
  simp only [width, Nat.card_prod, Nat.cast_mul]
  have := Alphabet.card_pos X
  have := Alphabet.card_pos Y
  exact Real.log_mul (by positivity) (by positivity)

/-- Permute second register controlled by first. -/
def byKey (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) :=
  (Equiv.refl X).prodShear f

@[simp] lemma byKey_apply (f : X → Equiv.Perm Y) (z : X × Y) :
    byKey f z = (z.1, f z.1 z.2) := rfl

@[simp] lemma byKey_symm_apply (f : X → Equiv.Perm Y) (z : X × Y) :
    (byKey f).symm z = (z.1, (f z.1).symm z.2) := rfl

section

variable [AddGroup Y]

/-- Shear of two registers on **labels**: $(X,Y)\mapsto(X,Y-f(X))$. -/
def shear (f : X → Y) : Equiv.Perm (X × Y) :=
  byKey (fun x => Equiv.subRight (f x))

@[simp] lemma shear_apply (f : X → Y) (z : X × Y) :
    shear f z = (z.1, z.2 - f z.1) := rfl

@[simp] lemma shear_symm_apply (f : X → Y) (z : X × Y) :
    (shear f).symm z = (z.1, z.2 + f z.1) := rfl

lemma shear_neg (f : X → Y) : shear (fun x => -f x) = (shear f).symm := by ext <;> simp

end

end OAI.NumberTheory.Transcendence.Schanuel
