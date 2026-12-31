module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# Test syntax

Common split test data across multiple LMS. Used in P1 Q and P7.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C]

inductive Test : Row C → Type u
  | zero (A) : Test A
  | shift {A} (m : Test A) (r : ℝ) : Test A
  | sum {A B} (h : Row.Same A B) (m : Test A) (n : Test B) : Test h.sum
  | act {A B} (e : Row.Iso A B) (m : Test A) : Test B

variable {t : Bool} (S : LMS C t) {A : Row C}

@[simp] noncomputable def Test.eval : {A : Row C} → Test A → S A
  | _, .zero _ => 0
  | _, .shift m r => BT.shift m.eval r
  | _, .sum h m n => S.sum h m.eval n.eval
  | _, .act e m => S.act e m.eval

theorem Test.split (m : Test A) : S.Split (m.eval S) := by
  induction m with
  | zero A => simpa only [eval] using Split.zero (S := S) A
  | shift m r ih => simpa only [eval] using ih.shift r
  | sum h m n i j => simpa only [eval] using i.sum j h
  | act e m ih => simpa only [eval] using ih.act e

variable {S}

theorem Split.exists_test {x : S A} (hx : S.Split x) : ∃ m : Test A, m.eval S = x := by
  induction hx with
  | zero A => exact ⟨.zero A, by rw [Test.eval]⟩
  | shift _ r ih =>
    obtain ⟨m, rfl⟩ := ih
    exact ⟨m.shift r, by rw [Test.eval]⟩
  | sum _ _ h i j =>
    obtain ⟨m, rfl⟩ := i
    obtain ⟨n, rfl⟩ := j
    exact ⟨.sum h m n, by rw [Test.eval]⟩
  | act _ e ih =>
    obtain ⟨m, rfl⟩ := ih
    exact ⟨.act e m, by rw [Test.eval]⟩

theorem Solar.map_test {t'} {T : LMS C t'} (R : S.Solar T) (m : Test A) :
    R (m.eval S) = m.eval T := by
  induction m with
  | zero A =>
    rw [Test.eval, Test.eval, ← dist_eq_zero, R.dist_zero, dist_self]
  | shift m r ih => rw [Test.eval, Test.eval, R.map_shift, ih]
  | sum h m n i j => rw [Test.eval, Test.eval, R.map_sum, i, j]
  | act e m ih => rw [Test.eval, Test.eval, R.map_act, ih]

end OAI.NumberTheory.Langlands.LMS
