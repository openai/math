module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.Analysis.Langlands.Scale

/-!
# P8 volleys of auxiliary lenses

One central slot, and `n` remote slots at consecutive pitches.
`Volley.Concentric` gives through crossing a **common lens**,
simply the first lens. Both the row (`low`, remotes at lower pitches)
and column (`high`) auxiliary recurrences can be proved with this shape.
The first lens can be made an almost-full fraction of every lens.
Compare the geometry in chamber L6.

These definitions are entirely finite and standard.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

structure Volley where
  /-- The direction in which we reach with remote slots. -/
  reach : Side
  p : Nat.Primes
  n : ℕ
  center : Box
  /-- Remote slot, used for 1 ≤ j ≤ n. -/
  target : ℕ → Box

namespace Volley

variable (v : Volley)

/-- pitch number at relative step count j. -/
def pitch (j : ℕ) : ℤ :=
  if v.reach = .low then -j else j

/-- lower of the two matched bands. -/
def band (j : ℕ) : Arc :=
  if v.reach = .low then (v.target j).band else v.center.band

/-- Expected lens mass on alignment. -/
def area (j : ℕ) : ℝ :=
  logPrime v.p * (v.band j).moment * v.center.age * (v.target j).age

/-- Duration sufficient to see all of lens 1. -/
def duration : ℝ :=
  (v.center.age + (v.target 1).age) * logPrime v.p * (v.band 1).upper

def shot (j : ℕ) : Shot where
  p := v.p
  j := j
  start := v.reach.flip


def start (K : Sky) : Shape K := box K .low v.center

def remote (K : Sky) (j : ℕ) : Shape K := box K v.reach (v.target j)

/-- All lenses contain the first. -/
structure Concentric : Prop where
  one : 1 ≤ v.n
  align : ∀ {j}, 1 ≤ j → j ≤ v.n →
    (v.target j).band = v.center.band.shift (v.pitch j * logPrime v.p)
  cross : ∀ {j}, 2 ≤ j → j ≤ v.n →
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross v.p (v.pitch 1 - v.pitch j) (v.target j) (v.target 1) 0 v.duration

end Volley

namespace Scale

variable (s : Scale) (d : Side)

def P : ℝ := if d = .low then s.Plo else s.Phi

/-- Candidate prime range. -/
def Range (p : Nat.Primes) : Prop := s.P d ≤ p.val ∧ (p.val : ℝ) ≤ 2 * s.P d

/-- Target slots for auxiliary recurrence pitches j ≥ 2. -/
def Remote (b : Box) : Prop := if d = .low then s.Low b else s.High b

/-- Coarse lower bound on lens area / slot mass. -/
def reward : ℝ :=
  Real.exp (-(if d = .low then s.M else s.M ^ 75) / 2)

end Scale

namespace Volley

/-- Criteria for an auxiliary volley avoiding the activated band `a`
(used j≥2). -/
structure Aux (v : Volley) (s : Scale) (a : Arc) : Prop extends v.Concentric where
  count : v.n = s.m
  range : s.Range v.reach v.p
  remote : ∀ {j}, 2 ≤ j → j ≤ v.n → s.Remote v.reach (v.target j)
  avoid : ∀ {j}, 2 ≤ j → j ≤ v.n → Disjoint a.region (v.target j).band.region
  size : ∀ {j}, 1 ≤ j → j ≤ v.n → v.center.mass * s.reward v.reach ≤ v.area j
  full : ∀ {j}, 1 ≤ j → j ≤ v.n → v.area j ≤ (1 + 100*s.d) * v.area 1

lemma log_pos (v : Volley) : 0 < logPrime v.p :=
  Real.log_pos (by exact_mod_cast v.p.prop.one_lt)

lemma area_pos (v : Volley) (j) : 0 < v.area j :=
  mul_pos (mul_pos (mul_pos v.log_pos (v.band j).moment_pos) v.center.pos) (v.target j).pos

lemma duration_pos (v : Volley) : 0 < v.duration :=
  mul_pos (mul_pos (add_pos v.center.pos (v.target 1).pos) v.log_pos) (v.band 1).upper_pos

end Volley

open Filter

/-- Enough auxiliary primes in the dyadic range. Typically from PNT. -/
def Frame.Supply {I : Type} {U : UFrame I} (s : Frame U) (d : Side)
    (allowed : I → Nat.Primes → Prop) : Prop :=
  ∃ A : I → Finset Nat.Primes, (∀ᶠ i in U.f, ∀ p ∈ A i, (s i).Range d p ∧ allowed i p) ∧
    ∃ R : I → ℝ, Moderate s.M (U.cls R) ∧ ∀ᶠ i in U.f, (s i).P d ≤ R i * (A i).card

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
