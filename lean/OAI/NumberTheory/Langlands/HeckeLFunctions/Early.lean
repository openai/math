module

public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLine
public import OAI.NumberTheory.Langlands.PicardTrace
public import OAI.NumberTheory.Langlands.EulerData.Known
public import OAI.NumberTheory.Langlands.GlobalTateAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
import OAI.NumberTheory.Langlands.FromWave
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Hecke GRH via Picard trace (before arbitrary local laws, before harmonic realization)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands

open Langlands.GlobalLanglandsGroup Langlands.FundamentalCurve Wave

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K] [Picard K]
    [MeasurableSpace K] [Wave K] [FieldLaws K] [PicardTrace K]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (χ : HeckeChar F) (hχ : χ.IsUnitary)

theorem pic_hasFreq :
    χ.euler.HasFreq (freqSub (KF K ι) (χ.picX K ι hχ).val) χ.pure := by
  let X := (χ.picX K ι hχ).val
  have h := (FieldLaws.time_sub (KF K ι)).hasFreq X.dual (D := χ.euler)
  rw [URep.Class.dual_dual, χ.pic_timeMult K ι hχ] at h
  apply h
  intro f hs hc
  simp_rw [← PicardTrace.trace (K := K) ι χ hχ hs hc]
  congr 1
  funext z
  rw [show X.char z = _ from χ.picX_char K ι hχ z]
  rfl

include K in
theorem unitaryGRH_of_picard [EulerData.ResidueTheory] [GlobalTate] : UnitaryGRH where
  grh {F} _ _ {χ} hχ :=
    (pic_hasFreq K (.of (algebraMap ℚ F)) χ hχ).weakSpectrum.grh
      (GlobalTate.continuation χ) (GlobalTate.hasFE hχ)

end OAI.NumberTheory.Langlands.HeckeLFunctions
