/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Dawn
public import OAI.NumberTheory.RankCircuits.Flags.Leakage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable (z : Archive)

/-- Normalized VF section height (at width x). -/
def sectionCost (x : ℝˢ) (X : (z.main.V x).Flag) :=
  - (z.main.sec x).dg X / z.main.G.res x

@[legal] theorem legal_sectionCost (x) : Legal (sectionCost z x) := by unfold sectionCost; legal

variable [PlaceAPI]

/-- High slot VF height (normalization μ). -/
def highCost (X : (z.main.X hiSlot).Flag) :=
  - (z.vf.body hiSlot 0).dg X / z.main.G.res hiSlot.mu

/-- Low slot VF height (normalization λ ν). -/
def lowCost (s : Slot) (X : (z.main.X s).Flag) :=
  - (z.vf.body s 0).dg X / z.main.G.res (wickRatio * s.nu)

@[legal] theorem legal_highCost : Legal (highCost z) := by unfold highCost; legal
@[legal] theorem legal_lowCost (s) : Legal (lowCost z s) := by unfold lowCost; legal

/-- VF input specification at high. The bound on degree is integrated
(height); neither its cuts nor the flag itself need to lie on any
particular mesh. -/
structure Ready (X : (z.main.X hiSlot).Flag) : Prop where
  box : X.box amplitude
  height : highCost z X ≤ z.main.G.res (Q 3000)
  spectator (P : z.k.mat z.Spect z.Spect) :
    NF.OK P → NF.ht P / z.main.n ≤ (Q 38000000)⁻¹ →
    z.main.Full (z.k.strand _ P) →
    (QS 35000000).Tiny (X.leak (z.main.ver hiSlot (z.k.strand _ P)) X).val

end OAI.NumberTheory.RankCircuits.VF
