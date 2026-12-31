module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.House
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DockLaw.Dock
public import OAI.NumberTheory.Langlands.ResolutionRegular

/-!
# Port realization interface

The law and the landing theorem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G]

/-- Regular motion system. -/
structure Window (D : R.wires.SubRightAct (TimeGroup G)) : Prop where
  reg : D.sub.Regular
  scales (z : TimeGroup G) {X : R.N} (x : D.sub.sys.pred X) :
    (R.ofN X).d (D.sub.incl (D.action.act z x)) = z.scale * (R.ofN X).d (D.sub.incl x)

open scoped Ac

structure IdleLaw {I : Type} [Serre.Available.{0}] (U : UFrame I)
    (D : R.wires.SubRightAct (TimeGroup G)) : Prop where
  idle_zero (X : Clear U R) (K) : ClearCut K → (Port.idle D X).d K = 0
  idle_le (X : Clear U R) (K) : (Port.idle D X).d K ≤ 0
  idle_tensor (X Y : Clear U R) :
    ((Port.idle D X).tensor (Port.idle D Y)).Alike (Port.idle D (X ⊗ₒ Y))
  idle_plus (X Y : Clear U R) :
    ((Port.idle D X).plus (Port.idle D Y)).Alike (Port.idle D (bip X Y))

class PortAPI : Prop where
  realize {I : Type} {U : UFrame I} [U.CI] {R T L : Arith} [R.NeutralTensor]
    [Serre.Available.{0}]
    {s : Map T L} (l : ALim U (fun _ => R) s)
    {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)} (h : Window D)
    (v : Place R) :
    Law U D ∧ IdleLaw U D ∧ DockLaw U D ∧ ∃ p : House l D v, p.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
