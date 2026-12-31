module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Coset cells at an omitted (or marked) prime

Paper 2 `fc:M:cosets`. Events are measurable sets. We specialize and evaluate lengths
at a fixed `e`. Splitting is direct sum modulo evaluated length zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type}
variable (l : t.Label G) {p : Nat.Primes} (e : P.Eval p)

/-- Splitting of the event `s` from its complement, on one slot window. -/
def Split (B : Box L) (w a b : ℝ) (s : Set G) : Prop :=
  e.len (l.spCell p B w a b s ⊓ l.spCell p B w a b sᶜ).obj = 0

/-- Slice `D_j`. -/
def slice (D : Set (TimeGroup G)) (p : Nat.Primes) (j : ℤ) : Set G :=
  {h | (Multiplicative.ofAdd (j * logPrime p), h) ∈ D}

variable [Group G] (D : Set (TimeGroup G))

/-- Right-invariance by `D ∩ G`. -/
def Invariant (s : Set G) : Prop :=
  ∀ k, (1, k) ∈ D → ∀ g, g ∈ s ↔ g * k ∈ s

variable [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Haar-proportional lengths. Also respect of events mod null. -/
structure Counts : Prop where
  length (B w a b) {s} : MeasurableSet s →
    e.len (l.spCell p B w a b s).obj = (haarProb G).real s *
      e.len (P.reduce p a b (t.S B w).obj)
  mono (B w a b) {s r} : MeasurableSet s → MeasurableSet r → s ≤ᵐ[haarProb G] r →
    l.spCell p B w a b s ≤ l.spCell p B w a b r

/-- Invariant events give direct sums and cross onto their translates, mod evaluated null.
For direct sums, binary partitions suffice by monotonicity and lengths. -/
structure Cosets : Prop extends Counts l e where
  split (B w a b) {s} : a ≤ b → MeasurableSet s → Invariant D s → Split l e B w a b s
  cross {j B C} (w) {a b s r} :
    Cross p j B C a b → MeasurableSet s → MeasurableSet r →
    Invariant D s → Invariant D r →
    (∀ k ∈ slice D p j, ∀ g, g ∈ s ↔ g * k ∈ r) →
    e.dx ((t.cross p B C w a b).push (l.spCell p B w a b s)) (l.spCell p C w a b r) = 0

/-- Converse of splitting: one positive window suffices to detect invariance mod null.
In particular the event comes from `G/H`: the representative there is σ-compact. -/
def Detected : Prop :=
  ∀ (B w) {a b s}, a < b → MeasurableSet s → Split l e B w a b s →
    ∃ r, IsSigmaCompact r ∧ s =ᵐ[haarProb G] r ∧ Invariant D r

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
