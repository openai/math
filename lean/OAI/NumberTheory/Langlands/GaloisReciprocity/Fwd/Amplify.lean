module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SectorAPI

/-!
# Tape amplification API

One can amplify tape multipliers by tensoring all tapes with the same
neutral object. This interface lists just the consequences needed for
grading sectors.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {R : Arith} {L : ℝ} {X : Type} [MeasurableSpace X]

structure Amplified (P : PrimePlaces R) (U : Set Nat.Primes) (d : ℝ)
    (t t' : SlotTape R L X) : Prop where
  lens {p j B C r} : t.Reads U p j B C r →
    (t'.lensPair P p r B C).law = (t.lensPair P p r B C).law
  paid {B : Box L} : B.mass < t.width →
    ∀ {c}, Paid t.base (t.slot B) c → Paid t'.base (t'.slot B) (d * c)
  offer {B : Box L} : B.mass < t.width →
    ∀ {s}, MeasurableSet s → ∀ {c e}, t.Offer B s e c → t'.Offer B s (d * e) (d * c)

/-- Can normalize the multiplier of a tower. -/
def HaveAmplification : Prop :=
  ∀ {A : Base} [A.Valid] {L : ℝ} {U : Set Nat.Primes} {d : ℝ}
    {T : ℕ → SlotTape A.R L Trial} {σ : Measure Trial},
    0 < d → (∀ n, (T n).Valid A.P U σ) →
    (∀ n, (T n).width = n + 1) →
    (∀ n, d * (T n).mult = 1) →
    (∀ {n m}, n < m → ∃ f, (T m).Projects (T n) f) →
    ∃ T', SlotTower A.P U T' σ ∧ ∀ n, Amplified A.P U d (T n) (T' n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
