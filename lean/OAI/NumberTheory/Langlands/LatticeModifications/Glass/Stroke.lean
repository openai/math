module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Gate
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Directions in slot products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Crystal
open scoped Classical
variable {α : Type} {Z : Finset ℕ}

/-- Directions rest/base-rise, dip, or axis. -/
abbrev Stroke (α : Type) := Option (Option α)
abbrev Stop (α : Type) := ℕ × Stroke α

def move (s : Stroke α) (z : α → ℝ) (η : ℝ) :=
  s.elim z (fun y => y.elim (dip z η) (rise z η))

def jog (η : Z → ℝ) (z : Z × α → ℝ) (s : Stop α) :=
  Function.uncurry fun k : Z =>
    if k.val = s.1 then move s.2 (Function.curry z k) (η k) else Function.curry z k

lemma move_mem {K : Set (α → ℝ)} {z η}
    (h : CanRise K z η) (s : Stroke α) :
    move s z η ∈ K := by
  rcases s with _ | (_ | i)
  · exact h.center
  · exact h.lower
  · exact h.upper _

lemma jog_away (η : Z → ℝ) (z : Z × α → ℝ) (s : Stop α) (h : s.1 ∉ Z) :
    jog η z s = z := by
  ext ⟨k, i⟩
  simp [jog, ne_of_mem_of_not_mem k.property h]

lemma jog_here (η : Z → ℝ) (z : Z × α → ℝ) (k : Z) (s : Stroke α) :
    Function.curry (jog η z (k, s)) k = move s (Function.curry z k) (η k) := by
  simp [jog]

lemma move_shift (s : Stroke α) (z : α → ℝ) (a b η : ℝ) :
    move s (a • z) (a*b*η) =
      a • (z + b • move s 0 η) := by
  ext i
  rcases s with _ | (_ | j)
  · simp [move]
  · simp [move, dip]
    ring
  · by_cases h : j = i
    · subst i
      simp [move, rise]
      ring
    · simp [move, rise, Ne.symm h]

lemma jog_shift (s : Stop α) (z : Z × α → ℝ) (a b : ℝ) (η : Z → ℝ) :
    jog ((a*b) • η) (a • z) s =
      a • (z + b • jog η 0 s) := by
  ext ⟨k, i⟩
  by_cases h : k.val = s.1
  · simp only [jog, Function.uncurry_apply_pair, ite_eq_left h, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply]
    exact congrFun (move_shift s.2 (Function.curry z k) a b (η k)) i
  · simp [jog, h]

variable [Fintype α]

def stops (Z : Finset ℕ) : Finset (Stop α) :=
  Z ×ˢ Finset.univ

@[simp]
lemma stop_mem (s : Stop α) : s ∈ stops Z ↔ s.1 ∈ Z := by simp [stops]

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
