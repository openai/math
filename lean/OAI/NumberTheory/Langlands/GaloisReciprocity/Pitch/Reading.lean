module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project

/-!
# Dyadic plateau interface

For a reading pair, price = sum of Busemann costs on opposed endpoints.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

def pitchedBox (p : Nat.Primes) (b : Arc) (i : ℤ) (x : ℝ) : Box where
  band := pitched p b i
  age := if 0 < x then x else 1
  pos := by split <;> [assumption; exact zero_lt_one]

lemma pitch_age (p : Nat.Primes) (b : Arc) (i : ℤ) {x} (h : 0 < x) :
    (pitchedBox p b i x).age = x := ite_eq_left h

/-- Root box at the deep reference age. -/
def Scale.reference (s : Scale) (p : Nat.Primes) (a : Arc) : Box :=
  pitchedBox p a 0 (s.Q (s.m^70))

structure Reading (g : Geo) (A : Alphabet) where
  B : Alphabet
  D : g.S.Flag B
  hot : Ray g → g.S.Flag (A.prod B)
  cold : Ray g → g.S.Flag (A.prod B)

namespace Reading
variable {g : Geo} {A : Alphabet} (t : Reading g A) (y : g.F.board.Flag A)
  (k : Skyview g)

def Opposed : Prop := ∀ τ, t.hot τ + t.cold τ = 0

/-- Obstruction to opposition, read through aperture at pitch `i`. -/
def price {b : Box} (a : Aperture g b) (i : ℤ) : ℝ :=
  (a.stage y).cost t.D (t.hot ∘ a.rays i) +
  (a.stage y).cost t.D (t.cold ∘ a.rays i)

def deep (s : Scale) (w : Window) (a : Arc) : ℝ :=
  t.price y (k w (s.reference w.p a)) 0

def weather (w : Window) (a : Arc) : Weather where
  root := a
  overhead := overhead w.p w.len
  price b i x := t.price y (k w (pitchedBox w.p b i x)) i

/-- Price in final viewing aperture at pitch `i` (relative to current). -/
def now (w : Window) (j : ℕ) (b : Arc) (i : ℤ) (x : ℝ) : ℝ :=
  t.price y (k w (physical j (pitchedBox w.p b i x))) (current w.p j + i)

end Reading

open Filter
open scoped Topology

namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U)
    {g : I → Geo} {A C : I → Alphabet}

def SoftRay (d : ∀ i, Ray (g i) → (g i).S.Flag (C i)) : Prop :=
  ∃ r, Moderate s.M (U.cls r) ∧ ∀ τ : ∀ i, Ray (g i), s.Soft r (fun i => d i (τ i))

structure Clear (t : ∀ i, Reading (g i) (A i)) : Prop where
  tame : s.Tame (fun i => (t i).D)
  opp : ∀ᶠ i in U.f, (t i).Opposed
  hot : s.SoftRay (fun i => (t i).hot)
  cold : s.SoftRay (fun i => (t i).cold)

variable (y : ∀ i, (g i).F.board.Flag (A i)) (k : ∀ i, Skyview (g i))

/-- Cost assumption for selecting a center. -/
def Cheap (t : ∀ i, Reading (g i) (A i)) (w : Window) (a : Arc) : Prop :=
  (U.cls fun i => (t i).deep (y i) (k i) (s i) w a) ≤ s.M ^ 60

def report (t : ∀ i, Reading (g i) (A i)) (w : Window) (a : Arc) (i : I) : Weather :=
  (t i).weather (y i) (k i) w a

/-- Weather law needed by consumers. -/
structure ClearLaw : Prop where
  valid (w : Window) (good : ∀ᶠ i in U.f, (g i).K.good w.p) (a : Arc)
      {t : ∀ i, Reading (g i) (A i)} (ht : s.Clear t)
      (cheap : s.Cheap y k t w a) :
    s.Valid (report y k t w a)
  /-- Use to bound deep prices via specialization at deeper own pitch. -/
  deep (w : Window) (good : ∀ᶠ i in U.f, (g i).K.good w.p) (a : Arc)
      {t : ∀ i, Reading (g i) (A i)} (ht : s.Clear t) (l : ℤ) :
    s.CostLE (U.cls fun i => (t i).deep (y i) (k i) (s i) w a)
      (3 * U.cls fun i => (t i).price (y i)
        (k i w ((s i).depth w.p a l)) ((s i).deep w.p l))

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
