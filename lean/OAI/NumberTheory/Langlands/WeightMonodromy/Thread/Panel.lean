module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.LabelScale

/-!
# Single-copy thermal panels

A panel of a label `L` is a sheet presenting probes on `L`. It is
parametrized by depth, as well as the calibration tag used in this
thermal system. We designate also a funding amount.

We use panels as symmetric endpoint presentations in the raw connector
system, replicating by the standard repetition count. With the right
normalization, our probes become valid ports. Then each panel corresponds
to a point of the raw LMS.

Two panels of the same label can be priced against one another: the sheet
product of probes (translating one panel by the gap), read out by summing
over all labels. This is a **single-copy** bill; thus we can prove metric
facts about panel points without thinking about repetition in our
comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

variable {K : Type} [Field K]

structure Panel (T : Thermal K) (L : Lab finiteKit) where
  draw : ℝ → T.Tag → Sheet Space (L → K)
  fund : ℝ

namespace Panel

variable {T : Thermal K} {A B : Lab finiteKit}

def gate (e : A.Gate B) (x : Panel T A) : Panel T B where
  draw b t := (x.draw b t).map (fun v i => v (e.symm i))
  fund := x.fund

def prod (x : Panel T A) (y : Panel T B) : Panel T (A.prod B) where
  draw b t :=
    (x.draw b t).map (fun v i => v i.1) * (y.draw b t).map (fun w i => w i.2)
  fund := x.fund + y.fund

variable (x y : Panel T A)

/-- The joint bill. -/
def bill (J : ℝ) (i : Index) (w : T.Sample i) : EReal :=
  (T.p i w).cost
    ((x.draw i.b (T.tag i w) *
        (y.draw i.b (T.tag i w)).place (pt (i.s * J) 0 + ·)).map
      (fun v => ∑ᶠ a, v a))

/-- Subtract funding amounts for both panels and the blank wire cost. -/
def net (J : ℝ) (i : Index) (w : T.Sample i) : EReal :=
  x.bill y J i w - ↑(x.fund + y.fund + i.s * J * logCard A)

end Panel
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
