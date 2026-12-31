module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual.Readings
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual.Locate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Twist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ClearBooks
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.GammaRules
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Press
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FaceAt
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SplitAngles
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PalettePressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SpotDetect

/-!
# Split comparison conclusion (modulo inputs)
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands

open GlobalLanglandsGroup

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K]

variable
    [GeoAPI] [WeightConjugation] [SmolderAPI] [Glass]
    [Sen.CycloUpperAPI] [LocalWeil.IndFiniteAPI] [ParamFamily.EulerTheory]
    [LocCompatible K] [LocSM1 K] [LocMackey K] [HasSt K]
    [ArchAPI K] [SatakeAPI K] [LiftAPI K] [Lines K] [WeakBase K] [BackwardZero K]
    [Plant K] [Comparison K (fun P => (P.comp (π K)).locFamily.euler)]

theorem split_of_comparison : FaceBound K ∧ SplitTrace K := by
  let := ProbeData.supply_of
  let := gammaLaws (K := K)
  let := (Actual.reads (K := K)).clearing
  let := archPressure Actual.readsArch (Actual.port K)
  let := Actual.locator (K := K)
  let := faceBound (Actual.port K)
  let := splitAngles K
  let := palettePressure (Actual.port K)
  let := hasStaff K
  exact ⟨inferInstance, splitTrace K⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
