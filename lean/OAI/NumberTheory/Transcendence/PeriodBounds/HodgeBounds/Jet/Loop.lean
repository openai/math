module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Trail
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Double
public import OAI.Analysis.PermutationMatrix


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights Equiv
open scoped Matrix.Norms.L2Operator

variable {X Y : Type}

/-- The ideal permutation on the doubled system. -/
def bidir (p : Perm (X × Y)) : Perm (X × Bool × Y) where
  toFun xyz :=
    let z := (if xyz.2.1 then p⁻¹ else p) (xyz.1, xyz.2.2)
    (z.1, xyz.2.1, z.2)
  invFun xyz :=
    let z := (if xyz.2.1 then p else p⁻¹) (xyz.1, xyz.2.2)
    (z.1, xyz.2.1, z.2)
  left_inv := by rintro ⟨x, b, y⟩; cases b <;> simp
  right_inv := by rintro ⟨x, b, y⟩; cases b <;> simp

/-- The permutation error condition on single steps, using
a running product `p` of the ideal permutations as vertex. -/
def Click [Fintype X] [DecidableEq X] (K d : ℝ) (p q : Perm X)
    (A : Matrix X X ℂ) : Prop :=
  ‖A - (q * p⁻¹).pmat ℂ‖ ≤ K * Real.exp (-d)

/-- Error relative to ideal inverse pairs. Includes bounds on
absolute log (hence also on the scaled version).
`l` bounds the number of steps in each direction separately. -/
def LoopError : Prop :=
  ∀ (K : ℝ) (_ : 0 ≤ K) (l : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d : ℝ} (_ : 0 ≤ d) {p : Perm (X × Y)} {A B : Matrix (X × Y) (X × Y) ℂ},
    Trail (Click K d) l 1 p A →
    Trail (Click K d) l 1 (p⁻¹) B →
    let U := double A B
    ‖U.val - (bidir p).pmat ℂ‖ ≤ C * Real.exp (-d) ∧
    ‖(U⁻¹).val - ((bidir p)⁻¹).pmat ℂ‖ ≤ C * Real.exp (-d) ∧
    |Real.log ‖U.val‖| ≤ C * Real.exp (-d) ∧
    |Real.log ‖(U⁻¹).val‖| ≤ C * Real.exp (-d)

/-- Product of ≤ `l` steps each within the norm budget. -/
def Loud [Fintype X] [DecidableEq X] (d : ℝ) (l : ℕ) (A : Matrix X X ℂ) : Prop :=
  Trail (fun _ _ U => ‖U‖ ≤ Real.exp d) l () () A

/-- Growth estimate for arbitrary loops, no short-step hypothesis.
Multiply both sides by any scale. -/
def LoopGrowth : Prop :=
  ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d : ℝ} (_ : 0 ≤ d) {A B : Matrix (X × Y) (X × Y) ℂ},
    Loud d l A → Loud d l B →
    let U := double A B
    |Real.log ‖U.val‖| ≤ C * (d + 1) ∧
    |Real.log ‖(U⁻¹).val‖| ≤ C * (d + 1)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
