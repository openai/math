module

public import OAI.NumberTheory.Langlands.LMS.Test

/-! Scaling a split test. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Test

variable {C : Ac} [Tensor C] [Rows C] {A : Row C}

/-- Scale every shift by the given real parameter. -/
@[simp] noncomputable def scale : {A : Row C} → Test A → ℝ → Test A
  | _, .zero A, _ => .zero A
  | _, .shift m r, t => .shift (m.scale t) (t * r)
  | _, .sum h m n, t => .sum h (m.scale t) (n.scale t)
  | _, .act e m, t => .act e (m.scale t)

@[simp] theorem scale_one (m : Test A) : m.scale 1 = m := by
  induction m <;> simp_all

@[simp] theorem scale_scale (m : Test A) (s t : ℝ) :
    (m.scale s).scale t = m.scale (t * s) := by
  induction m <;> simp_all [mul_assoc]

variable {tight : Bool} (S : LMS C tight)

/-- Evaluations of a test scaled by time. -/
noncomputable def path (m : Test A) (t : ℝ) : S A := (m.scale t).eval S

@[simp] theorem path_scale (m : Test A) (s t : ℝ) :
    (m.scale s).path S t = m.path S (t * s) := by
  rw [path, path, scale_scale]

@[simp] theorem path_one (m : Test A) : m.path S 1 = m.eval S := by
  rw [path, scale_one]

@[simp] theorem path_zero (A) (t : ℝ) : (Test.zero A).path S t = 0 := rfl

@[simp] theorem path_shift (m : Test A) (r t : ℝ) :
    (m.shift r).path S t = BT.shift (m.path S t) (t * r) := rfl

@[simp] theorem path_sum {B} (h : A.Same B) (m : Test A) (n : Test B) (t : ℝ) :
    (Test.sum h m n).path S t = S.sum h (m.path S t) (n.path S t) := rfl

@[simp] theorem path_act {B} (e : A.Iso B) (m : Test A) (t : ℝ) :
    (m.act e).path S t = S.act e (m.path S t) := rfl

@[simp] theorem path_at_zero (m : Test A) : m.path S 0 = 0 := by
  induction m <;> simp_all

end OAI.NumberTheory.Langlands.LMS.Test
