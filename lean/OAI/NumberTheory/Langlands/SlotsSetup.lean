module

public import OAI.NumberTheory.Langlands.SlotsStage
public import OAI.NumberTheory.Langlands.PortAPI

/-!
# Setup for slots and jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

/-- Setup for slots and jet functors. In addition for the theorems,
we assume `Ambient R`, G Hausdorff second countable, and the wires
contain the tape. -/
structure SlotSetup (l : t.Label G) (s : Sample P G) : Prop extends Jet.Setup l s where
  full : t.Full
  /-- Cofinality among regular lower semicontinuous profiles. -/
  cofinal : ∀ f, l.Regular f → LowerSemicontinuous f.toFun →
    ∃ g, f ≤ g ∧ Jet.Firm l g ∧ LowerSemicontinuous g.toFun

theorem SlotSetup.ofFirm {l : t.Label G} {s : Sample P G}
    (setup : Jet.Setup l s) (full : t.Full) (firm : ∀ f, l.Regular f → Jet.Firm l f) :
    SlotSetup l s :=
  ⟨setup, full, fun f hf cf => ⟨f, le_rfl, firm f hf, cf⟩⟩

/-- Obtain setup in phase systems. -/
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.slotSetup [Jet.SetupAPI] [Ambient R]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G}
    {m : PrimeMotion P G} (ph : l.Phase m) (full : t.Full) :
    SlotSetup l m.sample :=
  SlotSetup.ofFirm ph.jetSetup full (Jet.SetupAPI.phase ph).2

/-- Tape widths lie on the starting wires. -/
def WireClass.HasTape (W : WireClass R) (t : Tape P L) : Prop :=
  ∀ ⦃w⦄, 0 ≤ w → W.OK (t.T w)

variable [R.NeutralTensor]

theorem SlotSetup.hasTape {l : t.Label G} {s : Sample P G} (h : SlotSetup l s) :
    WireClass.all.HasTape t :=
  fun _ => h.tape.neutral

/-- A horizontal stage for a sample. -/
structure HStage.Horizontal {W : WireClass R} (S : HStage R W)
    (s : Sample P G) (close : Bool := false) : Prop extends S.Valid close where
  core ⦃X : W.N⦄ (p : (S.F.bundle X).Cut) :
    s.Core (W.ofN X) (S.realize.cut p)

end OAI.NumberTheory.Langlands.FundamentalCurve
