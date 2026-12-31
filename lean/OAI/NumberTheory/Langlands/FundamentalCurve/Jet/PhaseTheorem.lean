module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CoverMotion


/-!
# Theorems on jets and motion

Paper 2 `fc:M:jets`, `fc:M:level`, `fc:M:motion`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}


variable [R.NeutralTensor]
variable (l) (M : PrimeMotion P G)

/-- Conclusions at a phased tape (with the horizon and separation, as in
`Tape.Label.Phase`). The first two fields identify the horizontal wire
cuts with the `Core` coefficients and actions in `slots`. -/
structure Phased : Prop where
  core (X : R.N) (x : R.wires.pred X) :
    M.D.sub.mem x ↔ M.sample.Core (R.ofN X) x
  act (X : R.N) (x : R.wires.pred X) (z) :
    M.D.eval z x = M.sample.act (R.ofN X) z x
  /-- Jets on slots. -/
  slots : SlotTheorem l M.sample
  /-- The uniform estimate (all translated cuts). -/
  estimate (X : R.N) (x : R.wires.pred X) : M.D.sub.mem x →
    HasEstimate M (R.ofN X) (fun z => M.D.eval z x)
  /-- Stabilizer on primes retained for the phase. -/
  stabilizer : ∀ p ∈ M.retained, ∀ e z,
    M.D.TanStab (P.spec p) e z ↔ z ∈ Subgroup.zpowers (pitch p (M.h p e))

/-- Statement on a phase, without existential closure. -/
def PhaseTheorem : Prop :=
  ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {M : PrimeMotion P G},
    t.Full → l.Phase M → Phased l M

/-- Statement on a horizontal cover, using **any** realization. This combines with
the simultaneous qualification theorem (`RealizeAPI.single`):
that supplies the tape and primes, and this adds all jet and recovery claims,
avoiding any extension of the arithmetic. The cover cuts are retained horizontally
with their action by `D ≤ M.D`. See `IsCover` for the whole-wire
regular-label condition on covers. -/
def CoverTheorem : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] {L} {t : Tape B.P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {D : B.R.wires.SubRightAct (TimeGroup G)} {l : t.Label G}
    {M : PrimeMotion B.P G},
    IsCover B D → t.Full → l.Phase M → D ≤ M.D →
      Phased l M ∧ Recovered l D

theorem CoverTheorem.motion (h : CoverTheorem) : MotionTheorem :=
  fun B _ _ _ _ _ _ _ _ _ _ _ _ _ hd hf hp he => (h B hd hf hp he).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
