module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.StandardParams
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ze.Standard
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.ArtinFactors
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.ArtinProof
import OAI.NumberTheory.Langlands.URep.Class.GlobalLanglandsGroupTimeMult
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.HomDim

/-! P6 fun:artin via the spectral law. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

private lemma gal_clearing {X : URep.Class (ZF K ι)} {P : Param (AbsGal F)}
    (h : X.toParam = P.comp (ZF.gal K ι)) :
    clearing X.timeMult = (linearFactor 0 * linearFactor 1) ^ (Param.homDim 1 P) := by
  let f := ZF.gal K ι
  have h0 : X.timeMult 0 = Param.homDim 1 P := by
    rw [X.timeMult_at_zero, ← URep.Class.homDim_toParam, h, URep.Class.toParam_one,
      ← Param.comp_one f, Param.homDim_comp_of_denseRange]
    exact (ZF.gal_surjective K ι).denseRange
  have him : X.rep.Iso (P.rep.comp f.toMonoidHom) := by
    apply X.rep_toParam.symm.trans
    rw [h]
    exact P.unitary_of_compact.rep_comp f
  rw [clearing, finprod_eq_single _ 0]
  · simp [h0]
  · intro t ht
    rw [URep.Class.timeMult_eq_zero_of_const him _ ht, pow_zero]
    intro s
    change P.rep.ρ (KF.gal K ι 1) = 1
    rw [map_one, map_one]

variable [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K] [FullLocalRam K]
  [LocSM1 K] [LocCompatible K]
  [HasPicard K] [HasCoeff K] [WeakCorr K] [TwistCorr K] [Corr K] [ParamCorr K]
  [ArtinTheory]

theorem strongArtin (h : Ze K ι) : StrongArtin F := by
  have L : ArtinTransfer F := artinTransfer K
  have hd (P : Param (AbsGal F)) :
      (artinLift P).standardData = geometricArtin P := by
    rw [(standardParams h).euler, (L.solves P).params, geometricArtin_eq]
  have hc (P : Param (AbsGal F)) : ((linearFactor 0 * linearFactor 1) ^ (Param.homDim 1 P) *
      (geometricArtin P).completedCentered).EntireOrderOne := by
    rw [← gal_clearing (artinCoeff K ι P).eq, ← hd]
    exact (h.standard _).cleared
  exact {
    toArtinTransfer := L
    data := hd
    factors := fun P ↦ artinFactors P
    continuation := fun P ↦ by rw [← hd]; exact (h.standard _).continuation
    cleared := hc
    entire := fun P hs hn ↦ by
      classical
      simpa [Param.simple_one.homDim hs, hn.symm] using hc P }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
