module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Supermodularity in an arithmetic setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup
open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type}

variable (D : ArithSetup C V)

/-- Grade properties at a row. -/
structure Degrees (A : Row C) : Prop where
  cone : D.G.Cone
  good : GoodHeight D.wt D.height (D.sunMap A)
  height_shift (x : D.G A) (t : ℝ) : D.height (shift x t) = D.height x
  base (s : Finset V) (z : ∀ v, D.L v A) :
    Supermodular (fun x =>
      -baseCost D.wt D.height (fun v => D.sunMap A (.loc v)) s z x)

/-- Arithmetic theory including supermodularity. -/
structure StrongTheory : Prop extends D.Theory where
  base {A} : D.Neutral A → ∀ (s : Finset V) (z : ∀ v, D.L v A),
    Supermodular (fun x =>
      -baseCost D.wt D.height (fun v => D.sunMap A (.loc v)) s z x)

variable {D}

theorem StrongTheory.degrees (h : D.StrongTheory) {A} (ha : D.Neutral A) : D.Degrees A :=
  ⟨h.cone, h.goodHeight ha, h.height_shift ha, h.base ha⟩

end OAI.NumberTheory.Langlands.LMS.ArithSetup
