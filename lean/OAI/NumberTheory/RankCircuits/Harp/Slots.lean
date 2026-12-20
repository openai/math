/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternMix
public import OAI.NumberTheory.RankCircuits.Harp.Gentle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Arc

open NSA Growth ScaleSeq EC Igneous

open Pattern Square
variable {E : Env}

open scoped Classical

namespace Block

variable {X K : Type} [Field K] [CharZero K]

omit [CharZero K] in
noncomputable def slot (u : X → K) (n : ℕ) : ℕ :=
  Classical.epsilon fun k =>
    n * (Nat.card X + 1) ≤ k ∧ k ≤ n * (Nat.card X + 1) + Nat.card X ∧
    ∀ x, u x + k ≠ 0

lemma safe [Finite X] (u : X → K) (n : ℕ) :
    n * (Nat.card X + 1) ≤ slot u n ∧
    slot u n ≤ n * (Nat.card X + 1) + Nat.card X ∧
    ∀ x, u x + slot u n ≠ 0 := by
  refine Classical.epsilon_spec (p:=fun k : ℕ =>
    n * (Nat.card X + 1) ≤ k ∧ k ≤ n * (Nat.card X + 1) + Nat.card X ∧
    ∀ x, u x + k ≠ 0) ?_
  generalize n * (Nat.card X + 1) = a
  by_contra! bad
  choose x h using fun i : Fin (Nat.card X + 1) =>
    bad (a+i.val) (by omega) (by omega)
  have inj : Function.Injective x := by
    intro i j e
    have ei := h i
    rw [e] at ei
    have le : a+i.val = a+j.val := by
      exact_mod_cast add_left_cancel (ei.trans (h j).symm)
    omega
  have k := Nat.card_le_card_of_injective x inj
  rw [Nat.card_fin] at k
  omega

end Block

@[internal] def slot (u : Line E) (n : ℕˢ) : ℕˢ := ★(Block.slot u n)

lemma slot_safe (u : Line E) (n : ℕˢ) :
    Ringing (u + Pattern.cast E (slot u n)) := by
  standardize
  exact (Block.safe u n).2.2

lemma slot_mod (u : Line E) {n : ℕˢ} (mn : heightS.Mod n) :
    heightS.Mod (slot u n) := by
  have upper : (slot u n : ℝˢ) ≤ n * ((hcard (ToneSpace E) : ℝˢ) + 1)
      + hcard (ToneSpace E) := by
    standardize; exact_mod_cast (Block.safe u n).2.1
  trop [(toneSmall E).mod]

lemma slot_strict (u : Line E) : StrictMono (slot u) := by
  intro i j h
  standardize with h
  refine ((Block.safe u i).2.1.trans_lt ?_).trans_le (Block.safe u j).1
  suffices ∀ c : ℕ, i * (c+1)+c < j*(c+1) from this _
  intro c
  nlinarith

@[internal] def adjust (u : Line E) :=
  Pattern.cast E (slot u 0)

lemma soft_adjust (u : Line E) : Soft (adjust u) :=
  soft_cast _ (slot_mod _ (by trop [show ((0:ℕˢ):ℝˢ) = 0 by standardize; simp]))

lemma dyed_cast (t : ℕˢ) :
    Dyed (tileColor E) (Pattern.cast E t) := by standardize; intros; rfl

end OAI.NumberTheory.RankCircuits.Harp.Arc
