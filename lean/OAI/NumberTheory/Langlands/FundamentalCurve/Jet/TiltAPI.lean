module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.Degree.DegreeReg

/-!
# Balanced tensor tilt inequality

First factor coefficient `C`; second factor an interval of `S`. `X` a **lifted**
cut between the two cylinders. Assume a rank prefix bound with coefficient h: the
rank of the part of X in a cylinder is at most h times that of the cylinder's base
(both relative to the bottom of the interval).

Upper bound the degree of X by combining a two-target tilt on C with a degree
bound on S. If X fills the prefix bound at the endpoint (exact balance), can use
the value there on S directly. Compare the tilt step for Paper 1
`transfer:filtrations`, Paper 2 `fc:M:filtration`.

Also give one-target variants (using `Degree.reg`) without balance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (C S : R.Bundle) (p q : S.Cut)

local notation "botC" => AF.sub (tLeft C.gen) p
local notation "topC" => AF.sub (tLeft C.gen) q

/-- Cylinder of a target in the interval. -/
abbrev cylGrade (Y : C.Cut) : (C.tensor S).Cut :=
  grCut botC topC ((tRight S.gen).sub Y)

/-- Prefix rank bound in a rational interval. -/
structure Cap (X : (C.tensor S).Cut) (h : ℝ) : Prop where
  lo : S.Rational p
  hi : S.Rational q
  le : p ≤ q
  xlo : botC ≤ X
  xhi : X ≤ topC
  nonneg : 0 ≤ h
  bound (v) : p ≤ v → v ≤ q →
    rk (X ⊓ (tLeft C.gen).sub v) - rk botC ≤ h * (rk v - rk p)

/-- Upper affine bound for degree on an interval, measured from the lower endpoint. -/
def Budget (M t : ℝ) : Prop :=
  ∀ v, p ≤ v → v ≤ q → S.d v - S.d p ≤ ((M + t * (rk v - rk p) : ℝ) : EReal)

/-- Majorant by two distance penalties and an affine function. -/
structure Penalty (Y Z : C.Cut) (a b N r : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  bound (u) : C.d u ≤ ((a * dist u Y + b * dist u Z + N + r * rk u : ℝ) : EReal)

/-- Two forms: use any upper bound on S, or use exact value if balanced. -/
def BoundTilt : Prop :=
  ∀ {X h Y Z a b N r}, Cap C S p q X h → Penalty C Y Z a b N r →
    let cost := a * dist X (cylGrade C S p q Y) + b * dist X (cylGrade C S p q Z)
    let share := rk X - rk botC
    let D := (C.tensor S).d X - (C.tensor S).d botC
    (∀ {M t}, Budget S p q M t →
      D ≤ ((cost + N * (rk q - rk p) + h * M + (r + t) * share : ℝ) : EReal)) ∧
    (share = h * (rk q - rk p) →
      D ≤ ((cost + N * (rk q - rk p) + h * ((S.d q).toReal - (S.d p).toReal) +
        r * share : ℝ) : EReal))

/-- Cylinder, second-factor version. -/
abbrev cylGrade' (Y : C.Cut) : (S.tensor C).Cut :=
  grCut ((tRight C.gen).sub p) ((tRight C.gen).sub q) ((tLeft S.gen).sub Y)

structure TiltLaws [Coherent R] : Prop where
  bound : BoundTilt C S p q
  simple {X M n} : S.Rational p → S.Rational q → p ≤ q →
    botC ≤ X → X ≤ topC → Budget S p q M 0 → 0 ≤ n → ∀ Y,
    (C.tensor S).d X - (C.tensor S).d botC ≤
      ((n * dist X (cylGrade C S p q Y) + C.degree.reg n Y * (rk q - rk p) +
        C.rank * M : ℝ) : EReal)
  simple' {X M n} : S.Rational p → S.Rational q → p ≤ q →
    (tRight C.gen).sub p ≤ X → X ≤ (tRight C.gen).sub q →
    Budget S p q M 0 → 0 ≤ n → ∀ Y,
    (S.tensor C).d X - (S.tensor C).d ((tRight C.gen).sub p) ≤
      ((n * dist X (cylGrade' C S p q Y) + C.degree.reg n Y * (rk q - rk p) +
        C.rank * M : ℝ) : EReal)

class TiltAPI : Prop where
  tiltLaws {R : Arith} [Ambient R] (C S : R.Bundle) (p q : S.Cut) : TiltLaws C S p q

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
