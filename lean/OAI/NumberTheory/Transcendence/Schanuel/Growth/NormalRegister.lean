module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.InvariantSets
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Grading

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquareLimits

/-! Normality and square limit lemmas on digital registers. -/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register
open scoped Alphabet

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {α β : Type} [Finite α] [Finite β]
variable {n m : ι → ℕ}
variable {x x' : Register B n α} {y y' : Register B n β}

variable {a : ℕ → Register B n α} {b : ℕ → Register B n β}

namespace Register

theorem normal_pair : Normal (pair x y) (pair x' y') ↔ Normal x x' ∧ Normal y y' := by
  rw [pair, pair, normal_relabel (.addEquiv _), normal_pack]

theorem normal_conj : Normal (conj x) (conj x') ↔ Normal x x' := normal_relabel (.addEquiv _)

theorem normal_reindex (e : α ≃ β) : Normal (reindex e x) (reindex e x') ↔ Normal x x' :=
  normal_relabel (.addEquiv _)

theorem here_pair : Here (pair x y) (pair x' y') ↔ Here x x' ∧ Here y y' := by
  rw [pair, pair, here_relabel (.addEquiv _), here_pack]

theorem sqLim_pair :
    SqLim (fun j => pair (a j) (b j)) (pair x y) ↔ SqLim a x ∧ SqLim b y := by
  unfold pair
  rw [sqLim_relabel (.addEquiv _), sqLim_pack]

theorem sqLE_pair :
    SqLE (pair x y) (pair x' y') ↔ SqLE x x' ∧ SqLE y y' := by
  rw [pair, pair, sqLE_relabel (.addEquiv _), sqLE_pack]

end Register

namespace Growth.LimitState

theorem Normal.pair (h : Normal x x') (h' : Normal y y') :
    Normal (Register.pair x y) (Register.pair x' y') := normal_pair.mpr ⟨h,h'⟩

theorem Here.pair (h : Here x x') (h' : Here y y') :
    Here (Register.pair x y) (Register.pair x' y') := here_pair.mpr ⟨h,h'⟩

theorem Normal.lowBits (h : Normal x x') (e : m ≤ n) :
    Normal (Register.lowBits m x) (Register.lowBits m x') := by
  rw [lowBits_grade e, lowBits_grade e]
  exact h.gradeQuotient (tile_bitsChart _)

theorem Normal.highBits (h : Normal x x') (e : m ≤ n) :
    Normal (Register.highBits m x) (Register.highBits m x') := by
  rw [highBits_grade e, highBits_grade e]
  exact h.gradeKernel (tile_bitsChart _)

theorem SqLim.pair (h : SqLim a x) (h' : SqLim b y) :
    SqLim (fun j => Register.pair (a j) (b j)) (Register.pair x y) := sqLim_pair.mpr ⟨h,h'⟩

theorem SqLE.pair (h : SqLE x x') (h' : SqLE y y') :
    SqLE (Register.pair x y) (Register.pair x' y') := sqLE_pair.mpr ⟨h,h'⟩

end Growth.LimitState

end OAI.NumberTheory.Transcendence.Schanuel
