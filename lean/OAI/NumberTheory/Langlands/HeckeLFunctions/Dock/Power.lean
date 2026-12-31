module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mirror
public import OAI.NumberTheory.Langlands.JetCriterion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Sharp

/-!
# Power detector on mosaics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock

open ArithmeticIntersections Arith FundamentalCurve Pairing Forms Tower Scope

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {k : Type} [Field k] [Points k]

structure Power (D : Dock T k) (m : Metering D.U.K) (n : ℕ) : Prop where
  ready : D.Ready
  mosaic : Nonempty (Mosaic T n)
  chart : Nonempty (Fan.Chart T n)
  works (M : Mosaic T n) (C : Fan.Chart T n) :
    ∃ (v : (D.venue M C).Valid) (a : v.hall.Action),
      a.Law ∧ Axes.Scaffold (v.colors a) ∧ a.axes.Infra m ∧ a.axes.Sharp m

theorem Power.has {D : Dock T k} {m : Metering D.U.K} {n : ℕ} (h : D.Power m n) :
    Axes.Has m n := by
  obtain ⟨_,_,_,_,i,_⟩ := h.works h.mosaic.some h.chart.some
  exact ⟨_,i⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
