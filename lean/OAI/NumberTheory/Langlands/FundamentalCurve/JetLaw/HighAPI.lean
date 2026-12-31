module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-!
# High-slot bound (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith Filter

/-- Crossing down to a slot of thickness `h` through a common normalized depth. -/
structure LowBox (L : ℝ) where
  B : Box L
  h : ℝ
  pos : 0 < h
  lt : h < B.age
  d : ℝ
  nonneg : 0 ≤ d
  le : d ≤ (B.age - h) * B.band.lower

namespace LowBox

variable {L} (e : LowBox L)

def C (p : Nat.Primes) : Box L :=
  ⟨e.B.band.shift (-logPrime p), e.h, e.pos⟩

private theorem scale (p : Nat.Primes) (x) (hx : 0 < x) (a) :
    a * logPrime p * min x (x * Real.exp (-logPrime p)) = a * x * deltaPrime p := by
  have hy : x * Real.exp (-logPrime p) ≤ x :=
    mul_le_of_le_one_right hx.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logPrime_pos p).le))
  rw [min_eq_right hy, Real.exp_neg, exp_logPrime, deltaPrime]
  ring

theorem lower (p) (a) :
    a * logPrime p * min e.B.band.lower (e.C p).band.lower = a * e.B.band.lower * deltaPrime p := by
  simp only [C, FBand.shift_lower]
  exact scale p _ e.B.band.lower_pos a

theorem upper (p) (a) :
    a * logPrime p * min e.B.band.upper (e.C p).band.upper = a * e.B.band.upper * deltaPrime p := by
  simp only [C, FBand.shift_upper]
  exact scale p _ e.B.band.upper_pos a

theorem cross (p) : Cross p (-1) e.B (e.C p) (depthLo p e.d) 0 where
  band := by norm_num; rfl
  age := e.lt
  le := neg_nonpos.mpr (mul_nonneg e.nonneg (deltaPrime_pos p).le)
  bound := by
    rw [depthLo, zero_sub, neg_neg, crossDepth, e.lower]
    exact mul_le_mul_of_nonneg_right e.le (deltaPrime_pos p).le

variable {R : Arith} {P : PrimePlaces R}
variable (t : Tape P L) (w : ℝ)

/-- Variable family of target reductions. -/
abbrev low (i : PIndex P) : R.C :=
  P.reduceDepth i.2.1 e.d (t.S (e.C i.2.1) w).obj

abbrev arrow (i : PIndex P) :
    Mor (P.reduceDepth i.2.1 e.d (t.S e.B w).obj) (e.low t w i) :=
  t.cross i.2.1 e.B (e.C i.2.1) w (depthLo i.2.1 e.d) 0

/-- The high-slot colength inequality, both in the ultralimit lattice and
on representatives at returning evaluations. -/
structure Bound (γ : ReturnGerm P) : Prop where
  valid : γ.Valid (e.low t w)
  gap_push (Z : (t.S e.B w).Cut) :
    gap ⊤ (γ.push (e.arrow t w) (γ.bar (t.S e.B w) e.d fun _ => Z)) ≤
      e.h * e.B.band.upper * gap ⊤ Z
  eventually (Z : (t.S e.B w).Cut) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in γ.filter,
      i.2.evaluation.gap ⊤
        ((e.arrow t w i).push (P.spDepth i.2.1 e.d (t.S e.B w) Z))
        / deltaPrime i.2.1 ≤ e.h * e.B.band.upper * gap ⊤ Z + ε

end LowBox

class HighAPI : Prop where
  bound {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R}
    {L} {t : Tape P L} (ht : t.Valid) (e : LowBox L) (w) (γ : ReturnGerm P) :
    e.Bound t w γ

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
