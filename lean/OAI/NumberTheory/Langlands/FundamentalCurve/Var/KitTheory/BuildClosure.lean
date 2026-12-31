module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.KitTheory.BuildAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometry.GeometryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MaskClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Factory

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open ArithmeticIntersections

theorem KitTheory.proved : KitTheory := by
  let := KernelAPI.proved
  let := VolumeGeometry.proved
  let := StrongMaskGeometry.proved
  refine ⟨?_⟩
  intro R G _ _ _ _ _ _ _ _ _ _ _ t m ht p W a hw ha
  have v := VTape.valid ht
  exact Build.kit ht v ⟨fun x ↦ v.act.D_mem x,fun z x ↦ v.act.D_eval z x⟩ hw ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
