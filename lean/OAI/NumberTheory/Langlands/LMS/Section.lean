module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-! # Natural sections -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool}

/-- A global section respecting symmetry, sum, tensor. -/
structure Section (S : LMS C t) where
  val (A : Row C) : S A
  act {A B} (e : Row.Iso A B) : S.act e (val A) = val B
  sum {A B} (h : Row.Same A B) : val h.sum = S.sum h (val A) (val B)
  mul (A B) : val (A * B) = S.mul (val A) (val B)

variable {S : LMS C t}

instance : CoeFun (Section S) (fun _ => ∀ A, S A) := ⟨Section.val⟩

instance : Zero (Section S) where
  zero := {
    val := fun _ => 0
    act := fun e => S.act_zero e
    sum := fun h => (S.sum_zero_zero h).symm
    mul := fun A B => (S.mul_zero_zero A B).symm
  }

@[simp] theorem Section.zero_apply (A) : (0 : Section S) A = 0 := rfl

def Solar.sectionMap {u} {T : LMS C u} (R : S.Solar T) (p : S.Section) :
    T.Section where
  val A := R (p A)
  act e := by rw [← R.map_act, p.act]
  sum h := by rw [← R.map_sum, ← p.sum]
  mul A B := by rw [← R.map_mul, ← p.mul]

end OAI.NumberTheory.Langlands.LMS
