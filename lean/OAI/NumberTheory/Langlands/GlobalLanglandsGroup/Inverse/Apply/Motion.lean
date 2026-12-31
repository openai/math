module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.EulerBasic
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.ParamFamily.ConductorBound
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.URep.Class.Terms

/-!
# Pole detection on the geometric side
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply

open Analysis.Langlands Langlands Langlands.HeckeLFunctions

open _root_.NumberField _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {ι : ClosureHom ℚ F}

section Geometric

variable (X Y : URep.Class (ZF K ι))

private lemma family_mul :
    (X * Y).toParam.fullFamily = X.toParam.fullFamily * Y.toParam.fullFamily := by
  rw [URep.Class.toParam_mul]
  exact ParamFamily.ext (Param.dim_mul ..)
    (funext fun _ ↦ Param.comp_mul ..) (funext fun _ ↦ Param.comp_mul ..)

private lemma family_dim : X.toParam.fullFamily.dim = X.dim := X.dim_toParam

private lemma good_of (v : FinPlace F) (h : (X.toParam.fullFamily.finite v).Unramified) :
    Good X v where
  card := ((Param.card_eulerRoots_eq _).mpr h).trans
    ((X.toParam.fullFamily_compatibleDim.finite v).trans (family_dim X))
  norm _ hz := (X.unitary_toParam.fullFamily.finite v).norm_root
    (h.eulerRoots_frob ▸ (show _ ∈ (X.toParam.fullFamily.finite v).eulerRoots from hz))
  mul Z := by
    rw [URep.Class.euler, Param.fullEuler, family_mul]
    exact h.eulerRoots_mul (Z.toParam.fullFamily.finite v)

variable (K ι) in
theorem geometric [FullLocalBasic K] [PrimeDistribution K] : Geometric K ι where
  arch X v := X.unitary_toParam.fullFamily.infinite v
  good X := Eventually.mono X.toParam.fullFamily_almostUnramified (good_of X)
  degree X v := (X.toParam.fullFamily.finite v).card_eulerRoots_le.trans
    ((X.toParam.fullFamily_compatibleDim.finite v).trans (family_dim X)).le
  norm X v _ hz := (X.unitary_toParam.fullFamily.finite v).norm_eulerRoot_le hz
  ratio X Y h := by
    obtain ⟨B, hB⟩ := ParamFamily.exists_bound_conductor_div
      X.toParam.fullFamily_compatibleDim Y.toParam.fullFamily_compatibleDim
      X.toParam.fullFamily_almostUnramified Y.toParam.fullFamily_almostUnramified
      (by rw [family_dim, family_dim, h]) X.dim
    refine ⟨B, fun Z hz ↦ ?_⟩
    simp only [URep.Class.euler, Param.fullEuler, family_mul]
    exact hB _ Z.toParam.fullFamily_compatibleDim Z.toParam.fullFamily_almostUnramified
      (by rw [family_dim]; exact hz)

end Geometric

section Spectral

open Langlands.URep.Class Langlands.EulerData

omit [Stabilizers K] [FullLocal K] in
private theorem time_detect [HasPicard K] [Picard K] (X Y : URep.Class (ZF K ι))
    (xs : X.Simple) (ys : Y.Simple) (t : ℝ) (h : (X * Y).timeMult t ≠ 0) :
    ∃ (χ : HeckeChar F) (hχ : χ.IsUnitary),
      X = Y.dual * lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _) := by
  classical
  let f := (timeChar t).comp (IdeleClass.time F)⁻¹
  let χ : HeckeChar F :=
    { toMonoidHom := f.toMonoidHom.toHomUnits
      continuous_toFun := Units.continuous_iff.mpr
        ⟨f.continuous, f.continuous.comp continuous_inv⟩ }
  have hχ : χ.IsUnitary := fun _ ↦ norm_timeChar ..
  let ψ := χ.comp (picardGeom K ι)
  have hu : ψ.IsUnitary := fun _ ↦ hχ _
  let L := lineUnit ψ hu
  suffices he : X = Y.dual * L from ⟨χ, hχ, he⟩
  have e : (Units.coeHom ℂ).comp ψ.toMonoidHom =
      ((timeChar t).comp (ContinuousMonoidHom.fst _ _)).toMonoidHom := by
    apply MonoidHom.ext
    intro z
    change timeChar t (IdeleClass.time F (picardGeom K ι z))⁻¹ = timeChar t z.fst
    rw [picardGeom_apply, map_inv (IdeleClass.time F), inv_inv, Picard.time]
  have ei : L.rep.Iso (FRep.line ((timeChar t).comp
      (ContinuousMonoidHom.fst _ _)).toMonoidHom) := by
    rw [← e]
    exact rep_line _ _
  have em : L.homDim (X * Y) = (X * Y).timeMult t :=
    (L.rep_iso.symm.trans ei).homDim (X * Y).rep_iso.symm
  have yo : (Y.dual * L).Simple := (simple_mul_line ..).mpr (Y.simple_dual.mpr ys)
  by_contra ne
  rw [← em, mul_comm X, homDim_mul_right, mul_comm L, homDim_eq_of_simple _ _ yo xs,
    ite_eq_right (Ne.symm ne)] at h
  exact h rfl

variable (K ι) in
theorem spectral [HasPicard K] [Picard K] [HasSpectra K] [ParamFamily.EulerTheory]
    (ha : SpectralAnalyticTheorem) : Spectral K ι := by
  choose m hm using fun X : URep.Class (ZF K ι) ↦ HasSpectra.spectrum X
  have law (X) : AnalyticLaw X.euler (signedSpectrum (m X) X.timeMult) := ha
    (ParamFamily.eulerLaws.tempered X.toParam.fullFamily_compatibleDim
      X.unitary_toParam.fullFamily) (hm X)
  exact {
    continuation X := (law X).continuation
    reflect X _ s := by
      obtain ⟨_, e⟩ := (law X).fe
      rw [e.eqn s, norm_mul, e.norm_eq_one, one_mul, Complex.norm_conj]
    vertical X _ := (law X).vertical
    detect X Y xs ys h := by
      obtain ⟨s, hs⟩ := h
      apply time_detect X Y xs ys (-s.im)
      rw [(law _).ord, signedSpectrum] at hs
      split_ifs at hs <;> omega
  }

end Spectral

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply
