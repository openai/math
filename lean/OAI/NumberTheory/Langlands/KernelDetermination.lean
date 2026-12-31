module

public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit

/-!
# Determination of a nongeneric point by arbitrarily thin kernels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

variable [R.NeutralTensor] in
/-- Thin packet determination. We allow testing an arbitrary positive-mass profile
(not necessarily inducing slots). -/
def KernelDetermination (l : t.Label G) (s : Sample P G) : Prop :=
  ∀ x y : s.D.Pt,
    (∀ U ∈ 𝓝 (1 : TimeGroup G), ∀ c : ℝ, 0 < c →
      ∃ a : Profile G, 0 < a.mass ∧ a.Thin U c 1 ∧
        ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
          s.D.wsp x (X := n.inN) (l.kernel w a) =
            s.D.wsp y (X := n.inN) (l.kernel w a)) → x = y

class KernelDeterminationAPI : Prop where
  determination {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} :
    SlotSetup l s → (∀ f, l.Regular f → Jet.Firm l f) → s.D.Structured →
    KernelDetermination l s

variable [KernelDeterminationAPI] [Ambient R]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G}

theorem SlotSetup.determination {s : Sample P G} (h : SlotSetup l s)
    (firm : ∀ f, l.Regular f → Jet.Firm l f) (hs : s.D.Structured) :
    KernelDetermination l s :=
  KernelDeterminationAPI.determination h firm hs

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.determination [Jet.SetupAPI]
    {m : PrimeMotion P G} (ph : l.Phase m) (full : t.Full) (hs : m.sample.D.Structured) :
    KernelDetermination l m.sample :=
  (ph.slotSetup full).determination (fun _ => ph.firm) hs

end OAI.NumberTheory.Langlands.FundamentalCurve
