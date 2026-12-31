module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Pad

/-!
# Admissibility at a fee

As in FS:precision and FS:balance, to certify an active constraint
we test *with a fee*. Several paid constraints can be combined (even
imposed simultaneously), paying multiple fees. We apply this mechanism
at both scales; the fee will always be a *positive* combination of
readings in a chain.

For each fee system there is a basic passive reading, and we constrain
bodies hiding in its kernel.

In use, the two readings constituting the fee itself have bounded norm,
while the positive points for the bodies need not. The state is a bounded
point in the tube and inequalities of pairings are snapped.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-- Subgroup on single words, at each stage (independent of tags). -/
abbrev Kernel (P : Pad) := ∀ n, AddSubgroup (P.W n)

structure Fee (P : Pad) where
  base : Kernel P
  reserve : Kernel P
  le : base ≤ reserve
  bonus : ℕ

variable {P : Pad} {I : Tags}

/-- Assign to all tags. -/
def plain {X : ℕ → Type*} (x : ∀ n, X n) : ∀ n, I n → X n := fun n _ => x n

/-- Assign kernel reading. -/
def blanket (R : Kernel P) : Pack P I := pack (plain R)

variable {T : Tube.{0}}

def Sheet.flag (S : Sheet T P.paper I) (R : Kernel P) : Pt T := S.pos (blanket R)

namespace Fee

variable (F : Fee P) (S : Sheet T P.paper I)

/-- Fee point. -/
def due : Pt T := S.flag F.base + F.bonus • S.flag F.reserve

/-- Additional point for j paid fees when the base is already read. -/
def extra (j : ℕ) : Pt T :=
  (j-1) • S.flag F.base + (j * F.bonus) • S.flag F.reserve

/-- Weighted test, used at positive multiplicity j. -/
def test (A : Pack P I) (j : ℕ) : Pt T := S.pos A + F.extra S j

/-- Hypotheses on a state for the admissibility lemmas. -/
structure Funded (z : Pt T) (ρ : H) : Prop where
  bd : Bd z
  pay : ρ ≤ z ⬝ F.due S
  safe {A : Pack P I} : Good A → A ≤ blanket F.base → 0 ≤ z ⬝ S.neg A

/-- The state admits the body at given cost. -/
structure Admits (z : Pt T) (ρ : H) (A : Pack P I) (j : ℕ) : Prop where
  good : Good A
  inside : A ≤ blanket F.base
  pos : 0 < j
  bound : j * ρ ≤ z ⬝ F.test S A j

end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
