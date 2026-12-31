module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Word index conventions for separation

One slot of L bits, and n slots of L bits each.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Separation

abbrev Bits (L : ℕ) := Fin L → Bool

abbrev Words (L n : ℕ) := Fin n → Bits L

theorem card_bits (L : ℕ) : Fintype.card (Bits L) = 2^L := by
  simp [Bits]

theorem card_words (L n : ℕ) : Fintype.card (Words L n) = 2^(n * L) := by
  simp [Words, Bits, mul_comm n, pow_mul]

def wordsAdd (L n m : ℕ) : Words L (n + m) ≃ Words L n × Words L m where
  toFun x := (fun i => x (i.castAdd m), fun j => x (j.natAdd n))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

variable {L n m : ℕ}

@[simp] theorem wordsAdd_apply (x : Words L (n + m)) :
    wordsAdd L n m x = (fun i => x (i.castAdd m), fun j => x (j.natAdd n)) := rfl

@[simp] theorem wordsAdd_symm_apply (p : Words L n × Words L m) :
    (wordsAdd L n m).symm p = Fin.append p.1 p.2 := rfl

/-- Exchange a fresh slot with the given slot. -/
def exchange {ι : Type*} [DecidableEq ι] (α : Type*) (i : ι) :
    (α × (ι → α)) ≃ (α × (ι → α)) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv p := by simp
  right_inv p := by simp

variable {ι : Type*} [DecidableEq ι] {α : Type*}

@[simp] theorem exchange_apply (i : ι) (p : α × (ι → α)) :
    exchange α i p = (p.2 i, Function.update p.2 i p.1) := rfl

@[simp] theorem exchange_symm (i : ι) : (exchange α i).symm = exchange α i := rfl

end OAI.NumberTheory.Langlands.Separation
