module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GHZ

/-!
# Two-amplitude steps on replica registers

Syntax for *Arithmetic estimates* H and K (and shared with *p-adic Schanuel*). A factorization
`X ≃ L × H` and amplitudes on each part, in units of k, give a
reindexed product of GHZ template states at cloud level.

Related: D.Readout (more general reading by a statistic);
Current.Bilevel (in Glow); `exists_approximate_delta` in `Schanuel.Swap` (one amplitude).
Here simply record the operation to be used in expressions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [OperatorBounds] (F : ThermalInput) (n : ℕ)
  {X L H : Type} [Finite X] [Nonempty X] [Finite L] [Nonempty L] [Finite H] [Nonempty H]

/-- External reading; amplitudes `u` (low) and `v` (high) in units of `F.k`.
Intended for warm pages and nonnegative amplitudes. -/
def stepRead (e : X ≃ L × H) (u v : ℝ) : Hall F.C (F.page n X) :=
  run ((F.sites n).embed e.symm) <|
    run ((F.sites n).zip L H)
      (F.C.ghz (F.page n L) 0 (F.k * u) ⊠ F.C.ghz (F.page n H) 0 (F.k * v))

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
