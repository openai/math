module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF

open Matrix

/-- After cyclic pullback, a meromorphically trivial transition matrix splits into lines.
Here the generic trivialization hypothesis is expressed as a generically invertible
matrix of sections after a scalar twist. -/
def Splitting : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (M : Model p)
    {n : Type} [Fintype n] [DecidableEq n]
    (D : GL n M.L) (F : Matrix n n M.A) (d : ℤ),
    F.det ≠ 0 →
    D.val * F.map M.hi = ((p : M.L)^d) • F.map M.lo →
    ∃ h : ℕ, 0 < h ∧
    ∃ (w : n → ℤ) (X : ZMod h → GL n M.A),
      ∀ i, D.val * (X i).val.map M.hi =
        (X (i+1)).val.map M.lo * diagonal (fun j => (p : M.L)^(if i+1 = 0 then -w j else 0))

end OAI.NumberTheory.Transcendence.FF
