module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Clamping
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Activation

/-!
# §§G4–5: length remark and choosing stop parameters (*Arithmetic estimates*)

Statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

section
variable [Digit]
variable {α : Type}

abbrev Stick (B : Batch α) := ComplexBandFamily B Therm.unit Unit

def wick (B : Batch α) [B.VanishingBatch] : Stick B :=
  fun i => lantern (B.arena i) .unit

/-- For a batch B fix the growth parameter k (the ramp)
and the clamp parameter C. This determines the physical scale and
the operations used in this section. -/
structure Oven (B : Batch α) where
  K : LogScale B.U
  C : ℝ

namespace Oven

variable {B : Batch α} (o : Oven B)

abbrev k (i : α) := o.K.height i
abbrev r (i : α) := Real.log (o.k i)

variable [B.VanishingBatch]

def pinch (x : Stick B) : Stick B :=
  fun i => clamp (o.k i) o.C (x i)

def lower : Stick B :=
  fun i => stop _ (o.k i) o.C

def upper : Stick B :=
  fun i => stop _ (o.k i) (mirror o.C)

variable [Arena.Facts]

def Brackets (x : Stick B) : Prop :=
  o.lower.obj ≤ x.obj ∧ x.obj ≤ o.upper.obj

def Starts (a : Activation B) : Prop :=
  o.Brackets (wick B) ∧ o.Brackets (a.minus _) ∧ o.Brackets (a.plus _)

def Individual (x : Stick B) : Prop :=
  ∀ u : α → ℝ, (∀ᶠ i in B.U, u i ∈ Set.Icc (o.C * o.k i) ((o.C+1) * o.k i)) →
    let y := (wick B).dial u
    let z := (wick B).dial (-u)
    y.Good ∧ z.Good ∧ y.obj ≤ x.obj ∧ x.obj ≤ z.obj

def Ready (a : Activation B) : Prop :=
  o.Starts a ∧ o.Individual (wick B) ∧
  o.Individual (a.minus _) ∧ o.Individual (a.plus _)

/-- Idempotence, and fixing in order whenever bracketed
(in particular, for a successful choice of stop parameters and
any of the three distinguished nodes). -/
structure Repeatable : Prop where
  wick_good : (wick B).Good
  lower_good : o.lower.Good
  upper_good : o.upper.Good
  pinch_good {x : Stick B} (hx : x.Good) : (o.pinch x).Good
  monotone {x y : Stick B} (hx : x.Good) (hy : y.Good) (h : x.obj ≤ y.obj) :
    (o.pinch x).obj ≤ (o.pinch y).obj
  idem {x : Stick B} (hx : x.Good) :
    (o.pinch (o.pinch x)).obj = (o.pinch x).obj
  fixed {x : Stick B} (hx : x.Good) (hb : o.Brackets x) :
    (o.pinch x).obj = x.obj

end Oven
end

/-- Choosing stop parameters (§G5), and the length remark of §G4. -/
class ShuttersClaim : Prop where
  [facts : Arena.Facts]
  length [Digit] {d : Therm → Bond} {α : Type}
      (B : Batch α) [B.VanishingBatch]
      (K : LogScale B.U)
      (a : Activation B) (ha : a.TracedActivation K d)
      (t : Therm) (ht : 0 < t.width) :
    let x := a.minus t
    let y := a.plus t
    x.Good ∧ y.Good ∧
    x.obj ≠ y.obj ∧ x.obj.length = y.obj.length ∧
      ∀ᶠ i in B.U, x i ≠ y i ∧ (x i).length = (y i).length
  repeatable [Digit] {α : Type} (B : Batch α) [B.VanishingBatch]
      (o : Oven B) (wt : B.Trace o.K) :
    o.Repeatable
  threshold [Digit] (b : Bond) :
    ∀ᶠ C in atTop, ∀ {d : Therm → Bond} (_ : d Therm.unit = b)
      {α : Type} (B : Batch α) [B.VanishingBatch]
      (K : LogScale B.U),
      ∀ a : Activation B, a.TracedActivation K d → (Oven.mk K C).Ready a

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
