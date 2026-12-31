module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain

/-! # Pooling curtains on a book -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Filter DG

class CurtainSampleLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  sample {I ι : Type} {L : Lab ι} {U : UFrame I} {B : Catalog U L} {d : ℕ}
      {P : Press B.C} [Stable (B.K P).pre]
      (s : ∀ i, Performance (B.C i) N) :
    B.InPrint d P → (∀ᶠ i in U.f, B.scale i = 1) →
    (∀ᶠ i in U.f, (B.A i).Festive (s i)) →
    ∃ t, (B.print P).Festive t ∧
      Nonempty ((B.K P).SeriesMove (fun i => (s i).action) t.action) ∧
      ∀ q, B.Cash q → (∀ᶠ i in U.f, q i ∈ (B.A i).curtain (s i)) →
        (B.K P).take q ∈ (B.print P).curtain t

end OAI.NumberTheory.Langlands.LatticeModifications
