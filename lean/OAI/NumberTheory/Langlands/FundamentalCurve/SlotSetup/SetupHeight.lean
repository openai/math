module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI

/-!
# Height results from a slot setup

Convenience for the action and endomorphism slot transform at a phase
or general sample.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup

open ArithmeticIntersections Arith ED WireSys

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {R : Arith} [Ambient R]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {m : Sample P G}
  {s : Scalar R} (h : SlotSetup l m) (hs : s.Valid)
  (c : Bool) (hf : c = true → R.FormComplete)

include h hs hf

theorem heightSetup [OptimizationAPI] : m.D.HeightSetup s c where
  group := inferInstance
  scalar := hs
  coherent := inferInstance
  scales := h.good.optimizerLaws.D_scales
  continuous := h.good.optimizerLaws.toAction.D_continuous
  form := hf

variable [Division] [SlotsAPI] [HeightSlotAPI]
local notation "S" => m.D.sub.stage c

theorem selfTransform (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g) :
    SlotTransform m.D m.D.sub c c s ((S).jet S l m w 0 g)
      t.mult (l.slots.slot w g).deg g :=
  HeightSlotAPI.transform h rfl hs hf (le_refl _)
    (h.slots.horiz c hf).toValid w ((h.slots.all c hf).ok hg)

end OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup
