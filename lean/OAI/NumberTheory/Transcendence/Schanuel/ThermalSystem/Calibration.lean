module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.TemperaturePair
public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Maximum
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Gauge
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic

/-!
# Extra equipment

For our main application of thermal calibration we will need various
extra properties and structures on all the engines. Bundle them here
for convenience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem

open CAT Presentation Leakage

variable {ι : Type} {w : ThermalScale ι}

class Kit (E : ThermalSystem w) where
  [buffered : Buffered E]
  [gauge : Disk.Gauge E]
  [tightFix : TightFix E]
  unitCtrl : E.UnitCtrl
  dialLaw : MatrixIso.DiagonalLaw E
  flame : E.TwoTempBound peak
  pal : RowMaps E.cold
  tailed : pal.Tailed tailNorm

attribute [implicit_reducible] Kit.buffered
attribute [instance] Kit.buffered Kit.gauge Kit.tightFix

variable (E : ThermalSystem w)

lemma hasHol_of_gauge [Disk.Gauge E] : HasHol E where
  major f hf g hg x y c h := by
    refine Disk.Gauge.major f hf g ?_ x y c h
    rintro z (rfl|hz)
    · exact hg _ fun i => by simp
    · exact hg _ fun i => (hz i).le

variable [E.Kit]

instance Kit.hasHol : HasHol E := hasHol_of_gauge E

abbrev pal : RowMaps E.cold := Kit.pal

lemma tailed : E.pal.Tailed tailNorm := Kit.tailed

lemma unitCtrl : E.UnitCtrl := Kit.unitCtrl

lemma dialLaw : MatrixIso.DiagonalLaw E := Kit.dialLaw

lemma flame : E.TwoTempBound peak := Kit.flame

end OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem
