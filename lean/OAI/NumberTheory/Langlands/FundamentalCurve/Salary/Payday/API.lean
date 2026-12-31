module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama.Bazaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Bank
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Payday contract

Signed payments on the reel with readings in a tree-box.
Discharged (relative to lighter contracts)
in Salary.Closure.

Terminology cues: Stamp = matching certificate,
Seal = carrying scanner through lenses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Entangle Reactor Hull Spindle Var ED ED.Code Down _root_.MeasureTheory
open scoped Ac

open Mirror Hull.Cross ED.Torsion

/-- Signed alignment payments. -/
class Payday [Division] [TorsionData] [Phases] : Prop where
  paid {M : ModeAlg} {w : Tree}
      {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [LengthComplete C] [Space C]
      {D : Ac.{0}} [Abel D] [Measured D] [Tensor D] [LengthComplete D] [Space D]
      [TensorMeasured D]
      {N : Ac.{0}} [Abel N] [Measured N] [Space N]
      {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
      {I : Type} {x : I → C} {Z : D} {V : UFrame I} {τ : BaseToll Λ}
      {d : Diorama M Λ x Z} {s : Stamp N (d.show τ)}
      {G : Ac.{0}} [Abel G] [Measured G] [Space G]
      {S : Atelier G (Ticket M w)} [S.Tame] {A : Diagram w.channel G}
      {F : Cloth S A} [F.Still] {f : AF G D} {y : Lens f (A 0) (w.eval Z)}
      {Ω : Type} [MeasurableSpace Ω] {r : Reel F Ω} {row : Ω → LeafBox Λ w}
      (ci : V.CI)
      (hd : d.Valid V τ)
      (hs : s.Valid)
      (a : S.Illustration (F.m 0) d.s y)
      (stuck : ∀ j, Seal F y (s.post w j))
      (hr : r.Valid)
      (record : Recorded y (d.l.meter w) r.m row) :
    r.Flush (LeafBox.ofToll ∘ τ) row

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
