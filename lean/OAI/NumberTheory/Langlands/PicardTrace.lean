module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Wave traces of Hecke characters

Interface for the scalar identity in P2 `fc:picard:wave`.
-/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

open Langlands.GlobalLanglandsGroup Langlands.FundamentalCurve
open scoped ContDiff

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  [MeasurableSpace K] [Wave K]

class PicardTrace : Prop where
  trace {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (χ : HeckeChar F) (hχ : χ.IsUnitary)
    {h : ℝ → ℂ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * (χ (picard K ι z) : ℂ)) =
      χ.euler.trace h

variable [PicardTrace K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem PicardTrace.trace_one {h : ℝ → ℂ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.Lsub (KF K ι) (fun z => h z.1.toAdd) = (1 : HeckeChar F).euler.trace h := by
  simpa using PicardTrace.trace (K := K) ι 1 .one hs hc

end OAI.NumberTheory.Langlands
