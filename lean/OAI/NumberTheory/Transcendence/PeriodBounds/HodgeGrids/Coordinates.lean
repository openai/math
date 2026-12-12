module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Matrix.Normed

/-!
# Hodge grid language

*Arithmetic estimates* §G–H and *p-adic Schanuel*. Based on these manuscripts;
`PairGauge` lets us parameterize the X,H,Y quantities so as not to depend
on energy syntax here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Metric Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet

def upper (z : ℂ) : Matrix Bool Bool ℂ :=
  .of (fun i j => if i = j then 1 else if i then 0 else z)

def lower (z : ℂ) : Matrix Bool Bool ℂ := (upper z).transpose

variable [Digit]

section pad

variable {A : Arena} {t : Therm}

variable {I : Type} [Finite I]

open Classical in
def conjMatrix (I : Type) : Matrix (I × Bool) (I × Bool) ℝ :=
  .diagonal (fun i => if i.2 then -1 else 1)

def StateSpace.conj (x : ComplexState A t I) : ComplexState A t I := x.act (conjMatrix I)

def StateSpace.family (x : I → StateSpace A t Unit) : StateSpace A t I :=
  (StateSpace.pile x).reindex (Equiv.prodPUnit I)

def StateSpace.cfamily (x : I → ComplexState A t Unit) : ComplexState A t I :=
  (StateSpace.cpile x).creindex (Equiv.prodPUnit I)

def pick {X : Type*} (a b : X) (i : Bool) := if i then b else a

def pair (a b : ComplexState A t Unit) : ComplexState A t Bool :=
  StateSpace.cfamily (pick a b)

open scoped Matrix.Norms.Frobenius in
/-- Upper bound on infinitesimal speed for the full complex GL orbit. -/
def OrbitBound {I : Type} [Fintype I] [DecidableEq I] (x : ComplexState A t I) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ᶠ g in 𝓝 (1 : Matrix I I ℂ),
    dist (x.wire g) x ≤ (C + ε) * ‖g - 1‖

def ShearBound (a b : ComplexState A t Unit) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z, dist ((pair a b).wire (upper z)) (pair a b) ≤ C * ‖z‖

structure PairGauge where
  M : {A : Arena} → {t : Therm} → ComplexState A t Unit → ComplexState A t Unit → ℝ → ℝ → ℝ

variable (P : PairGauge)
def PairGauge.X (a b : ComplexState A t Unit) := P.M a b 1 0
def PairGauge.Y (a b : ComplexState A t Unit) := P.M a b 0 1
def PairGauge.H (a b : ComplexState A t Unit) := P.M a b 1 1

def StateSpace.graphValue (x y : ComplexState A t Unit) (z : ℂ) :=
  (pair x y).wire (upper z)

def Grid.Disc (positive : Bool) (f : ℂ → ℂ) :=
  DiffContOnCl ℂ (if positive then f else fun z => star (f z)) (ball 0 1)

/-- The comparison for every disk; `b` multiplies squared distances to
convert to macroscopic units. -/
def StateSpace.Interpolates (positive : Bool) (x y : ComplexState A t Unit) (R ε b : ℝ) : Prop :=
  ∀ f, Grid.Disc positive f → Set.MapsTo f (closedBall 0 1) (closedBall 0 R) →
  ∃ u : C(Circle, ComplexState A t Bool), (∀ z, u z = x.graphValue y (f z)) ∧
    b * dist (x.graphValue y (f 0)) (wCenter u) ^ 2 ≤ ε

end pad

end OAI.NumberTheory.Transcendence.PeriodBounds
