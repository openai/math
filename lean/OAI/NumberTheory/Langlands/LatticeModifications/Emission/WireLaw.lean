module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.WireFits.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Certifies

/-!
# Certified yearly widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply
open scoped Ac

/-- Add-on to SpanLaw: every pair of loops built from raw fitting pairs on a grain
auxiliary certifies the widening. -/
class WireLaw : Prop where
  certifies [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
      {P : PairYears K S} {U : UFrame I} {r} {s} :
    P.Regular U r s → ∀ {bt n F m}, P.Both U bt n F m → ∀ {i p d},
      P.WireFits U F m s (x := i) p d → ∀ c,
      (P.yr.plate U c F m).Certifies (P.wide.plate U c F m) r p d

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
