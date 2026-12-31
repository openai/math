module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Time

/-!
# Generation implies horizon: assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable [LengthComplete R.G]

/-- fc:lev:generation. Here the Rank API supplies only the pre-horizon probe.
The alignment hypothesis is discharged using actual_aligned. -/
theorem generation [HaveTapeRank] [EvalRank] [PNT.PrimeTheorem]
    {m : PrimeMotion P G} (ph : l.PrePhase m)
    (hd : Dense (Subgroup.closure {z | ∃ p ∈ m.retained, ∃ e, z = m.alpha p e} :
      Set (TimeGroup G)))
    (align : ∀ p, l.ValidAt p (m.h p) → ∀ e, Aligns l e (m.alpha p e)) :
    m.Horizon := by
  apply rev_iff.mpr
  intro f hf hk
  refine vague (hasTime ph.motion) hd ?_ hf hk
  rintro _ ⟨p, hp, e, rfl⟩
  have v : l.ValidAt p (m.h p) := ⟨ph.tape, ph.label, ph.subset hp, ph.localAt hp⟩
  exact period v ph.probe (align p v e) rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
