module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat

/-!
# A family of diagonal lines in an active realization

Data of the lines (`Diagonal`) and their separation and leakage properties
(`Diagonal.Good`). The main theorem target here is existence of some valid
active realization with good diagonal data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

namespace Active

/-- A family of lines, one system for each passive axis. -/
structure Diagonal (e : T.Active y) where
  /-- Diagonal profile lines. -/
  lines (i : J) (hi : i ≠ y) : Lines T.K e.R

namespace Diagonal

open Filter TimeGroup

variable {e : T.Active y} (d : e.Diagonal)

abbrev negative (i : J) (hi : i ≠ y) := (d.lines i hi).negative
abbrev place (i : J) (hi : i ≠ y) := (d.lines i hi).place
abbrev box (i : J) (hi : i ≠ y) := (d.lines i hi).box

/-- Exact leakage from profile `p` through line depth `b`, testing the
quotient slot corresponding to a profile `f` at the active position.
Conditional only on rationality of the active kernel.

In the realized tape this says the (saturated, clear) `i`-kernel
maps into the slot times the negative line. We write the equivalent
preimage statement, which does not need naming the quotient bundle.
-/
def Through (i : J) (hi : i ≠ y) (A : T.Atlas) [A.Valid] (p b : Profile T.K)
    (f : Profile T.K) {w : ℝ} (hw : 0 ≤ w) : Prop :=
  let U := e.model.bundle (A.wire hw)
  let k := e.cut (A.kernel y hw f)
  U.Rational k →
    U.sat (e.cut (A.kernel i hw p)) ≤
      U.sat k ⊔ U.shadow (d.negative i hi b +ᵥ U.form)

/-- Leakage through almost the full depth, eventually in thinness,
uniform in widths bounded away from zero. -/
def Leaks (i : J) (hi : i ≠ y) (A : T.Atlas) [A.Valid] (p : Profile T.K) : Prop :=
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ b ≤ p, p.mass - b.mass ≤ ε ∧
    ∀ᶠ f in Profile.thin T.K, ∀ (w : ℝ) (_ : c ≤ w) (hw' : 0 ≤ w),
      d.Through i hi A p b f hw'

class Good : Prop where
  /-- Distinct diagonals are coprime. -/
  cross {i j} (hne : i ≠ j) (hi : i ≠ y) (hj : j ≠ y)
      (p hp q hq) : (d.place i hi p hp).Coprime (d.place j hj q hq)
  /-- Diagonal variables are fresh: all reductions have torsion disjoint
  from any old torsion. -/
  fresh (i hi p hp a b) : e.m.IsFresh ((d.place i hi p hp).window a b)
  /-- Exact leakage through arbitrarily close depths, on profiles
  lower semicontinuous a.e. (includes Jordan). -/
  leaks (i hi) (A : T.Atlas) [A.Valid] (p)
      (h : ∀ᵐ z ∂kappa T.K, LowerSemicontinuousAt p.toFun z) :
      d.Leaks i hi A p

theorem leaks [d.Good] (i hi) (A : T.Atlas) [A.Valid] (p : Profile T.K)
    (h : ∀ᵐ z ∂kappa T.K, LowerSemicontinuousAt p.toFun z) :
    d.Leaks i hi A p :=
  Good.leaks i hi A p h

theorem leaks_jordan [d.Good] (i hi) (A : T.Atlas) [A.Valid] (p : Profile T.K)
    (h : p.Jordan) : d.Leaks i hi A p :=
  d.leaks i hi A p (h.mono fun _ hz => hz.lowerSemicontinuousAt)

end Diagonal
end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
