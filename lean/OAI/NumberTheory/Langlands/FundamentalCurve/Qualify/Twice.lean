module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-!
# Persistence after ultrapowers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Filter

/-- Witness that m exhibits T as a trimmed ultrapower of R using U, with
ordinary size control. -/
def StepUp {R T : Arith} (U : UFrame ℕ) (m : Map R T) : Prop :=
  Full T ∧ Trimmed T ∧ SizeProfile (I := ℕ) (fun _ => R) T ∧
  ∃ (L : Arith) (s : Map T L) (l : ALim U (fun _ => R) s), Nonempty (Diagonal l.pass m)

def primeAbove {R T : Arith} (m : Map R T) (P : PrimePlaces R) : PrimePlaces T :=
  .canonical (m.place ∘ P.place)

/-- The generic, phase, jet slot, and action conclusions persist
after two countable trimmed ultrapowers. Apply to the output of
qualification in the original base; this gives the explicit form
of extension mentioned in Paper 2 Theorem Q:qualification. -/
def Twice : Prop :=
  ∀ (U : UFrame ℕ) [U.CI] (R : Arith) [Full R] [Trimmed R],
    ∃ (S T : Arith) (a : Map R S) (b : Map S T),
    StepUp U a ∧ StepUp U b ∧
    let m := a.seq b
    m.Strong ∧
    ∀ {P : PrimePlaces R} {L} {t : Tape P L},
      t.uses ∈ cofinite → t.Full →
      ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
        [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [T2Space G] [SecondCountableTopology G]
        {l : t.Label G} {d : PrimeMotion P G},
        l.Phase d →
        let Q := primeAbove m P
        let k := l.map m Q
        let e := d.extend m Q
        m.Matches P Q t.uses ∧
        (t.map m Q).Full ∧ k.Phase e ∧
        Jet.SlotTheorem k e.sample ∧
        ∀ (A : R.Bundle),
          (A.Neutral → (m.bundle A).Neutral) ∧ (m.bundle A).rank = A.rank ∧
          ∀ (X : A.Cut),
            (A.Rational X → (m.bundle A).Rational (m.g.sub X)) ∧
            rk (m.g.sub X) = rk X ∧
            (m.bundle A).d (m.g.sub X) = A.d X ∧
            (d.sample.Core A X →
              e.sample.Core (m.bundle A) (m.g.sub X) ∧
              ∀ z, e.sample.act (m.bundle A) z (m.g.sub X) = m.g.sub (d.sample.act A z X))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
