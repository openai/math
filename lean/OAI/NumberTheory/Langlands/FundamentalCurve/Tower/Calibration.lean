module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.Cyl

/-!
# Scalar-time calibration via Artin comparison
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Wave
open scoped ContDiff

variable [ArtinComparison] [ArtinLevelAPI] [HaveWave] {B : Base} [B.Valid]
  (T : Tower B) [T.Valid]

/-- Calibration in the time variable. -/
public theorem time_calibration :
    ∃ D : ExplicitData, D.logQ = 0 ∧ D.neg = 0 ∧ (∀ f, D.shiftSum f = f 0) ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        L T.K (fun z ↦ h z.1.toAdd) = D.trace h := by
  let F : GField := ⊥
  let e : F ≃+* ℚ := LField.botEquiv
  have hsub {K : Type} [Field K] (u v : F →+* K) : u = v := by
    have ee : u.comp e.symm.toRingHom = v.comp e.symm.toRingHom := Subsingleton.elim _ _
    apply RingHom.ext
    rintro x
    obtain ⟨x,rfl⟩ := e.symm.surjective x
    exact RingHom.congr_fun ee x
  choose w hw using FinPlace.p_surjective (K := F)
  have hmf : MatchesFrob F (B.artin F).retainedᶜ (B.artin F).law := by
    refine MatchesFrob.of_cofinite (Filter.Eventually.of_forall fun p _ ↦
      Filter.Eventually.of_forall fun σ ↦ ⟨w p, hw p, ?_⟩)
    exact DFunLike.ext _ _ (RingHom.congr_fun (hsub σ.toRingEquiv.toRingHom
      ((w p).arFrob ℚ).toRingEquiv.toRingHom))
  have ha := ArtinComparison.spec (1 : UDual Gal(F/ℚ))
  refine ⟨_, ?_, ha.neg, ?_, fun h hd hc ↦ ?_⟩
  · have hh := (ha.logQ w hw).tsum_eq.symm
    simpa [artinCharge] using hh
  · let φ := (algebraMap ℚ ℂ).comp e.toRingHom
    have he : NumberField.ComplexEmbedding.IsConj φ (1 : Gal(F/ℚ)) := hsub _ _
    intro f
    rw [ha.shiftSum he]
    norm_num
  · have hl := ArtinLevelAPI.level B F
    have hwave := HaveLevelWave.level hl
    let : Wave Gal(F/ℚ) := (B.artin F).toWave
    have ep := (HaveWave.proj hl (T.proj_artin F)).dist_eq (TimeGroup.cylTest_of_time hd hc)
    have et := hwave.char 1 hd hc
    rw [ArtinComparison.smooth hwave.spectrum hmf _ hd hc] at et
    simp only [UDual.char_one, Pi.one_apply, mul_one] at et
    rw [UDual.char_one]
    exact ep.trans et

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
