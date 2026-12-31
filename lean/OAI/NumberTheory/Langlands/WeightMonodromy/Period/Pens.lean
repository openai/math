module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockDial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.Truth.PaintTruth
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Paint blocks for calibration

The family of blocks used for each source and target probe, and the
required identities. These are plain (not depending on markers). Identities
are tested via evaluations satisfying Truth at the indicated primary width;
evaluation need not be faithful.

Though constructed using analytic matrices, the families here retain only
the data at actual probes. The ability to transfer along these families
will be packaged separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Matrix

namespace Run

variable (r : Run)

/-- Sequence of paint coefficients. -/
abbrev Dye (b : Bool) := ℕ → Paint r.P.p (r.P.sheet b)

/-- Sequence of d-by-d matrices, bundled over the sequence ring. -/
abbrev Pigment (b : Bool) := BoxMat r.P.d (r.Dye b)

/-- One paint block per tag and sheet. -/
abbrev Palette := ∀ b, r.C.Tags → r.Pigment b

/-- Sequence of local Galois elements. -/
abbrev Sail := ℕ → AbsGal r.P.L

def Sails (h : r.Sail) (j : ℕ → ℕ) : Prop :=
  ∀ i, AbsGal.degree r.P.L (h i) = Multiplicative.ofAdd (j i : ZHat)

/-- The matrix of an integral coefficient sequence. -/
def coeffDye (b : Bool)
    (M : ℕ → BoxMat r.P.d (r.P.sheet b).O) : r.Pigment b :=
  Matrix.of fun a c i => Paint.ofO _ _ (M i a c)

def sailDye (b : Bool) (h : r.Sail) : r.Pigment b :=
  r.coeffDye b fun i => (r.P.sheet b).A (r.P.loc.galMap (h i))

/-- Plain horizontal evaluation criterion. -/
abbrev TrueDye (w : Window) {b : Bool} {R : Type} [Ring R] (F : r.Dye b →+* R) : Prop :=
  Paint.Truth UFrame.omega.f (fun i => r.height i b) (r.energy w) F

def EqAt (w : Window) {b : Bool} (X Y : r.Pigment b) : Prop :=
  ∀ {R : Type} [Ring R] (F : r.Dye b →+* R), r.TrueDye w F →
    F.mapMatrix X = F.mapMatrix Y

def UnitAt (w : Window) {b : Bool} (X : r.Pigment b) : Prop :=
  ∀ {R : Type} [Ring R] (F : r.Dye b →+* R), r.TrueDye w F →
    IsUnit (F.mapMatrix X) ∧ IsUnit (F.mapMatrix X)ᵀ

end Run

/-- Periods and the probes' palettes.
* U: initial matrix, V: final target period matrix.
* W: invertible matrix used with N to identify tag 1 at the Hermite target.
* H: source-path index type for Hermite. F k: ditto for the final phase
  (probe at slot k).
* h, f: palette assignments (and corresponding local translates),
  primed at target.
-/
structure Pens (r : Run) where
  U : ∀ b, r.Pigment b
  V : ∀ b, r.Pigment b
  W : r.Pigment false
  H : Type
  F : r.C.Tags → Type
  h : H → r.Palette
  hSail : H → r.Sail
  u : H → ℕ → ℕ
  h' : r.Palette
  hSail' : r.Sail
  f : ∀ k, F k → r.Palette
  fSail : ∀ k, F k → r.Sail
  f' : r.C.Tags → r.Palette
  fSail' : r.Sail

namespace Pens

variable {r : Run} (P : Pens r)

/-- Sequence of Kummer entries. -/
def dye (s : P.H) : r.Dye false := fun i => P.u s i

structure Valid : Prop where
  h_degree (s) : r.Sails (P.hSail s) (fun _ => 0)
  h_degree' : r.Sails P.hSail' (fun _ => 1)
  f_degree (k s) : r.Sails (P.fSail k s) (fun i => r.shift i k)
  f_degree' : r.Sails P.fSail' r.J
  unit_U (b) : r.UnitAt .first (P.U b)
  unit_V (b) : r.UnitAt .third (P.V b)
  unit_W : r.UnitAt .second P.W

  /-- First sheet Hermite identity. -/
  h_first (s : P.H) :
    r.EqAt .first (∑ k : r.C.Tags, P.dye s ^ k.val • P.h s false k)
      (P.U false * r.sailDye false (P.hSail s))
  /-- First sheet positive-degree terms land already in ND. -/
  h_high (s k) : k ≠ 0 → proj r.P.first.co * P.h s false k = 0
  h_second (s : P.H) :
    r.EqAt .first (P.h s true 0)
      (proj r.P.second.co * P.U true * r.sailDye true (P.hSail s))
  h_zero (s k) : k ≠ 0 → P.h s true k = 0
  h_zero' (k) : k ≠ 0 → P.h' true k = 0
  h_one : P.h' false 1 = r.coeffDye false (fun _ => r.P.first.N) * P.W

  f_source (k s b) :
    r.EqAt .second (P.f k s b k)
      (proj (r.P.sheet b).co * P.U b * r.sailDye b (P.fSail k s))
  f_target (k b) :
    r.EqAt .third (P.f' k b k)
      (r.coeffDye b (fun i => (r.P.sheet b).power (r.shift i k)) * P.V b)

end Pens

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
