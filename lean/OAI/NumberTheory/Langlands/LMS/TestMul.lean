module

public import OAI.NumberTheory.Langlands.LMS.Test.TestScale
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Products of split tests. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS
namespace Test

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C}

/-- A test presenting the product of zero and `n`. -/
def zeroMul (A : Row C) : {B : Row C} → Test B → Test (A * B)
  | _, .zero _ => .zero _
  | _, .shift m r => .shift (m.zeroMul A) r
  | _, .sum h m n => .act (Row.Iso.mulSum A h).symm (.sum _ (m.zeroMul A) (n.zeroMul A))
  | _, .act e m => .act ((Row.Iso.refl A).mul e) (m.zeroMul A)

/-- A test presenting the product of `m` and `n`. -/
def mul : {A : Row C} → Test A → Test B → Test (A * B)
  | _, .zero _, n => n.zeroMul _
  | _, .shift m r, n => .shift (m.mul n) r
  | _, .sum h m m', n =>
      .act (Row.Iso.sumMul h B).symm (.sum _ (m.mul n) (m'.mul n))
  | _, .act e m, n => .act (e.mul (.refl B)) (m.mul n)

@[simp] theorem scale_zeroMul (A : Row C) (n : Test B) (t : ℝ) :
    (n.zeroMul A).scale t = (n.scale t).zeroMul A := by
  induction n <;> simp_all [zeroMul]

@[simp] theorem scale_mul (m : Test A) (n : Test B) (t : ℝ) :
    (m.mul n).scale t = (m.scale t).mul (n.scale t) := by
  induction m <;> simp_all [mul]

variable {tight : Bool} (S : LMS C tight)

@[simp] theorem eval_zeroMul (A : Row C) (n : Test B) :
    (n.zeroMul A).eval S = S.mul 0 (n.eval S) := by
  induction n with
  | zero => simp [zeroMul]
  | shift _ _ ih => simp only [zeroMul, eval, ih, S.mul_shift]
  | sum _ _ _ i j =>
    rw [zeroMul, eval, eval, eval, i, j, ← S.act_mulSum, S.act_symm_act]
  | act _ _ i => simp only [zeroMul, eval, i, S.act_mul, S.act_refl]

@[simp] theorem eval_mul (m : Test A) (n : Test B) :
    (m.mul n).eval S = S.mul (m.eval S) (n.eval S) := by
  induction m with
  | zero => simp [mul]
  | shift _ _ ih => simp only [mul, eval, ih, S.shift_mul]
  | sum _ _ _ i j =>
    rw [mul, eval, eval, eval, i, j, ← S.act_sumMul, S.act_symm_act]
  | act _ _ i => simp only [mul, eval, i, S.act_mul, S.act_refl]

@[simp] theorem path_mul (m : Test A) (n : Test B) (t : ℝ) :
    (m.mul n).path S t = S.mul (m.path S t) (n.path S t) := by
  simp only [path, scale_mul, eval_mul]

end Test

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C} {tight : Bool} {S : LMS C tight}

theorem Split.mul {x : S A} {y : S B} (hx : S.Split x) (hy : S.Split y) :
    S.Split (S.mul x y) := by
  obtain ⟨m, rfl⟩ := hx.exists_test
  obtain ⟨n, rfl⟩ := hy.exists_test
  rw [← Test.eval_mul]
  exact Test.split _ _

end OAI.NumberTheory.Langlands.LMS

