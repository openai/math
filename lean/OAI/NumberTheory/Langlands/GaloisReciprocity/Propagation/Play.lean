module

public import OAI.NumberTheory.Langlands.SparseDefs
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Word geometry interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-- Two colors marked on low/high label pairs. -/
structure Marks (Λ : Type) where
  quiet : Λ → Λ → Prop
  flash : Λ → Λ → Prop

structure Play (Ω Λ : Type) where
  x : Λ → BookPoint Ω
  u : BookPoint Ω
  -- final trial
  v : BookPoint Ω
  star : Λ → Equiv.Perm Ω

namespace Play
variable {Ω Λ : Type}
variable (w : Play Ω Λ) (m : Marks Λ) (ε g : ℝ)

/-- Transformed input. -/
def y (l h : Λ) := (w.x l).comap (w.star h)

/-- Tests for a book with length a. -/
structure Checks {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    (a : ℝ) (B : Book Ω X) : Prop where
  angle (l : Λ) : pairing (B (w.x l)) (B w.u) = 0
  gain (l : Λ) : pairing (B (w.x l)) (B w.v) = g * a
  quiet (l h) : m.quiet l h → dist (B (w.x l)) (B (w.y l h)) ^ 2 ≤ ε ^ 2 * a
  flash (l h) : m.flash l h → dist (coneAdd (B (w.y l h)) (B w.u)) 0 ^ 2 ≤ ε ^ 2 * a


variable [Finite Ω]
structure Ready (ρ : ℝ) : Prop where
  inv (h : Λ) : w.star h * w.star h = 1
  ex (l) : ρ * (w.x l).energy = 1
  eu : ρ * w.u.energy = 1
  ev : ρ * w.v.energy = g
  checks {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] {a : ℝ} (ha : 0 ≤ a)
    (B : Book Ω X) : B.rate = a * ρ → B.Sparse → w.Checks m ε g a B
