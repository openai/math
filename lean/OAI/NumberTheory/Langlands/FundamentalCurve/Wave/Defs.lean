module

public import OAI.NumberTheory.Langlands.TimeGroup.Open

/-!
# The distribution on the full group (data)

Part of P2 §9. The raw data of the wave; properties in later files
include the Lévy and spectral formulas at every Lie level. `L` uses unbundled test
functions, and all formulas using it refer to smooth cylindrical tests. `freqRaw`
is indexed by characters as ordinary functions; this keeps the data interface
independent of representation theory. Use `Wave.freq` for the same measure indexed
by irreducible representations. Only values on their characters are specified;
others are junk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory

/-- Data of the wave of P2. -/
class Wave (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] where
  /-- Distribution evaluated on a test. -/
  distValue : (TimeGroup K → ℂ) → ℂ
  /-- Lévy measure, as a measure on the whole group giving the identity mass zero. -/
  levy : Measure (TimeGroup K)
  /-- Frequency measure `Z_ρ`, indexed by the character of ρ. -/
  freqRaw : (K → ℂ) → Measure ℝ

namespace Wave

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Distribution. -/
def L (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K] :
    (TimeGroup K → ℂ) → ℂ :=
  distValue

/-- Lévy measure. -/
def omega (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K] :
    Measure (TimeGroup K) :=
  levy

/-- Field subgroup normalization, (9.2.1). -/
def Lsub (H : OpenSubgroup K) (f : TimeGroup H → ℂ) : ℂ :=
  H.index * L K (TimeGroup.extend H f)

/-- Field subgroup normalization, (9.2.1). -/
def omegaSub (H : OpenSubgroup K) : Measure (TimeGroup H) :=
  TimeGroup.subMeasure H (omega K)

end Wave
end OAI.NumberTheory.Langlands.FundamentalCurve
