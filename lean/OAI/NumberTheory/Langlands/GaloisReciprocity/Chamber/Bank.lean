module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Digit
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Marker endpoint conventions

Physical readings in one `Bank`, which has passive Gaussian temperatures,
an index set (`Pane`) for the pieces in one calculation, one hidden alphabet Y,
and any number of fresh marker registers.
Flags `Bank.End` will be eligible for velocity output when each pane has the
same Gaussian law.

The piecewise split may depend on the whole calculation. These conventions
**omit spectator registers**: the actual calculation can play these endpoints
on top of active flags. We use pullback readings: `p.get` is what is warmed,
and to perform a substitution in a formula we use the gate with the substitution
as its **inverse**.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open ProbabilityTheory

/-- Passive thermal temperatures (measurement conventions of P8).
A small interface: vector labels use no extra structure. -/
structure Thermal (S : Static) where
  rate : ℝ
  heat (A : Alphabet) : ℝ → S.Flag A
  rate_nonneg : 0 ≤ rate
  gaussian (A : Alphabet) (t) :
    (heat A t).law = gaussianReal 0 (t ^ 2 * (rate * Real.log (Nat.card A))).toNNReal
  zero (A) : heat A 0 = 0
  add (A t u) : heat A t + heat A u = heat A (t + u)
  gate {A B} (e : Lab.Gate A B) (t) : S.run e.port (heat A t) = heat B t

  prod (A B t) :
    heat (Lab.prod A B) t = S.run (.left _ _) (heat A t) + S.run (.right _ _) (heat B t)
  ctrl {A B} (p q : Port A B) (h : p.get = q.get) (t) (ht : 0 ≤ t) :
    S.run p (heat A t) = S.run q (heat A t)

def Thermal.tag {S} (T : Thermal S) {A B} (p : Port A B) (t : ℝ) : S.Flag B :=
  S.run p (T.heat A t)

variable {R ι : Type} [CommRing R]

namespace DigitPack

abbrev Solo (g : DigitPack R) : Alphabet := Lab.ofFinite g.S

abbrev Mark (g : DigitPack R) (ι : Type) [Finite ι] : Alphabet :=
  Lab.ofFinite (ι → g.S)

abbrev Auto (g : DigitPack R) (ι : Type) := (ι → g.S) ≃ₗ[g.S] (ι → g.S)

variable (g : DigitPack R) [Finite ι]

/-- GL substitution as gate with that inverse. -/
def substitution (e : g.Auto ι) : (g.Mark ι).Gate (g.Mark ι) :=
  ⟨e.symm.toEquiv, trivial⟩

def coord [DecidableEq ι] (j : ι) : Port g.Solo (g.Mark ι) where
  get z := z j
  put z := Function.update z j
  get_put _ _ := Function.update_self ..
  put_get _ := Function.update_eq_self ..
  put_put _ _ _ := Function.update_idem ..

end DigitPack

/-- Workspace for physical endpoints. Normalization may vary until
taking a physical limit. Parameter `ι` indexes the axes. -/
structure Bank (R : Type) [CommRing R] (_ι : Type) where
  g : DigitPack R
  S : Static
  T : Thermal S
  Y : Alphabet
  Pane : Type

namespace Bank

variable (b : Bank R ι)

def hiddenRate : ℝ := b.T.rate * Real.log (Nat.card b.Y)

def markerRate : ℝ := b.T.rate * Real.log (Nat.card b.g.S)

variable [Finite ι]

abbrev Mkr := b.g.Mark ι

abbrev Auto := b.g.Auto ι

abbrev Label := b.Y.prod b.Mkr

abbrev End := b.Pane → b.S.Flag b.Label

abbrev Sensor := b.Pane → b.Y → b.g.S

abbrev Kick := b.Pane → b.g.S → Equiv.Perm b.Y

/-- Extend endpoint on markers. -/
def marker (D : b.S.Flag b.Mkr) : b.End :=
  fun _ => b.S.run (.right _ _) D

def substGate (e : b.Auto) : b.Label.Gate b.Label :=
  (Lab.Gate.refl _).prod (b.g.substitution e)

def move (e : b.Auto) (D : b.End) : b.End :=
  fun i => b.S.run (b.substGate e).port (D i)

/-- Hidden heating. -/
def hidden (t : ℝ) : b.End :=
  fun _ => b.T.tag (.left _ _) t

def shift (r : b.Y → ι → b.g.S) : b.Label.Gate b.Label :=
  ⟨{ toFun := fun (y, z) => (y, z - r y)
     invFun := fun (y, z) => (y, z + r y)
     left_inv := fun (y, z) => by simp
     right_inv := fun (y, z) => by simp }, trivial⟩

/-- Gate whose inverse is `y ← q(z_j)(y)`. -/
def kick (j : ι) (q : b.g.S → Equiv.Perm b.Y) : b.Label.Gate b.Label :=
  ⟨{ toFun := fun (y, z) => ((q (z j)).symm y, z)
     invFun := fun (y, z) => (q (z j) y, z)
     left_inv := fun (y, z) => by simp
     right_inv := fun (y, z) => by simp }, trivial⟩

variable [DecidableEq ι]

def axis (j : ι) (t : ℝ) : b.End :=
  b.marker (b.T.tag (b.g.coord j) t)

/-- Heating the reading `z_j + r(y)`. Further lifts `D_v` can be specified
by `move` along a shear of markers. -/
def row (j : ι) (r : b.Sensor) : b.End :=
  fun i => b.S.run (b.shift (fun y => Pi.single j (r i y))).port (b.axis j 1 i)

/-- Column endpoint by cooling marker j, then kick substitution. -/
def col (j : ι) (q : b.Kick) : b.End :=
  fun i => b.S.run (b.kick j (q i)).port (b.axis j (-1) i)

end Bank
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
