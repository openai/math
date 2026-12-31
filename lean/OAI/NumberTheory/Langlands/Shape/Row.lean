module

public import OAI.NumberTheory.Langlands.Shape

/-! Standard right-associated tensor word shape. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

/-- Right-associated tensor word, including a unit at the end. -/
abbrev row (n : ℕ) : Shape :=
  Nat.rec one (fun _ s => leaf.pair s) n

theorem row_zero : row 0 = one := rfl
theorem row_succ (n : ℕ) : row (n+1) = leaf.pair (row n) := rfl

/-- Positions of `row` from left to right. -/
def rowEquiv (n : ℕ) : (row n).pos ≃ Fin n :=
  Nat.rec (motive := fun n => (row n).pos ≃ Fin n)
    ⟨Empty.elim, Fin.elim0, fun i => Empty.elim i, fun i => Fin.elim0 i⟩
    (fun n e => {
      toFun := Sum.elim (fun _ => 0) (fun i => (e i).succ)
      invFun := Fin.cases (motive := fun _ => Unit ⊕ (row n).pos)
        (.inl ()) (fun j => .inr (e.symm j))
      left_inv := by
        rintro (_ | i)
        · rfl
        · simp
      right_inv := by
        intro j
        cases j using Fin.cases <;> simp
    })
    n

@[simp] theorem rowEquiv_inl (n : ℕ) :
    rowEquiv (n+1) (.inl ()) = 0 := rfl

@[simp] theorem rowEquiv_inr (n : ℕ) (i : (row n).pos) :
    rowEquiv (n+1) (.inr i) = (rowEquiv n i).succ := rfl

end OAI.NumberTheory.Langlands.Shape
