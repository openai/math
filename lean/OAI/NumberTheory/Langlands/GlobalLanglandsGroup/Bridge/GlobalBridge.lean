module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.RepresentationTheory.Langlands.SCusp.CuspExist
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.GlobalProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit.LimitProof
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.Unimodular

/-!
# Proofs: cuspidal globalization, spectral support

Gives `Bridge.globalization` (pu:globalization) and `Bridge.limitMult`
(used to globalize Steinberg) from interfaces.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory MGL Poincare

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

lemma auto_right [NeZero n] {φ : G → ℂ} (h : IsAutoL2 φ) (g : G) :
    IsAutoL2 (fun x ↦ φ (x * g)) := by
  have hc : Continuous (fun x ↦ φ (x * g)) :=
    h.continuous.comp (continuous_id.mul continuous_const)
  refine ⟨hc, fun a x ↦ ?_, fun t x ↦ ?_, ?_⟩
  · rw [mul_assoc, h.rational]
  · rw [mul_assoc, h.split_inv]
  · have he := autoMeasure_right (h.continuous.norm.pow 2).stronglyMeasurable
      (fun a x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (h.rational a x))
      (fun t x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (h.split_inv t x)) g
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (he.integrable_iff.mpr
        ((memLp_two_iff_integrable_sq_norm h.memLp.aestronglyMeasurable).mp h.memLp))

lemma cusp_right {φ : G → ℂ} (h : IsCuspidal φ) (g : G) :
    IsCuspidal (fun x ↦ φ (x * g)) := by
  intro a b e ha hb y
  simpa only [mul_assoc] using h a b e ha hb (y * g)

lemma frame [HaveCuspDecomp] [NeZero n] : Nonempty (Frame F n) := by
  obtain ⟨D⟩ := HaveCuspDecomp.exists_data n F
  refine ⟨{
    I := D.I
    π := D.cusp
    centered := D.centered
    proj i := D.proj i
    add _ _ _ _ _ := map_add ..
    smul _ _ _ _ := map_smul ..
    right := ?_
    corr := ?_
  }⟩
  · intro i φ hφ c g
    rw [← D.proj_right i hφ]
    exact map_smul (D.proj i) c (fun x ↦ φ (x*g))
  · intro φ hφ hc g
    simpa only [l2Corr, fun i ↦ D.proj_right i hφ] using
      D.parseval hφ hc (auto_right hφ g) (cusp_right hc g)

lemma rad_block [HaveUnipotentDHaar F] {ι : Type} [Fintype ι] [LinearOrder ι]
    (s : Blocks n ι) : RadPeriodLaws s F where
  finite := by
    have := (s.isPeriod_unipotent F).prob
    infer_instance
  right {φ} hc hr u hu g := by
    let f (x : s.unipotent (Adele F)) := φ (x.val * g)
    have hf : Continuous f := hc.comp (continuous_subtype_val.mul continuous_const)
    have hp : LeftPeriodic (s.unipotentRat F).range f := by
      rintro _ ⟨a,rfl⟩ x
      change φ (rat a.val * x.val * g) = φ (x.val * g)
      rw [mul_assoc, hr]
    simpa only [radPeriod, f, Subgroup.coe_mul, mul_assoc] using
      (s.isPeriod_unipotent F).invariant hf hp ⟨u,hu⟩

lemma rad [HaveUnipotentDHaar F] : RadLaws F :=
  fun _ _ _ ↦ rad_block _

public theorem globalization [HaveUnipotentDHaar F] [HaveCuspDecomp] [HasFiniteVolume]
    [HasFlath] [HasNonarchAdmissibility] [BZ.AllBasicTheory] [SCusp.CuspExist]
    (he : CharacterExtension F) : Globalization F := by
  refine globalization_of_inputs {
    finite _ _ := inferInstance
    pos _ _ := inferInstance
    frame _ _ := frame
    rad := rad
    ratFinite _ _ _ := finite_preimage_rat
    modulus _ := IdeleClass.modulus_mk _
    tw π _ hu := (π.rep_twist _ hu).symm
    factor π v _ hx := π.base.exists_loc_intertwiner v hx
    sm _ π := π.sm_irred
    basic _ := inferInstance
    central _ σ := σ.toIrr.hasCentral
    central_unitary _ σ := σ.toIrr.central_isUnitary σ.unitary
  } ?_ he
  intro v m _
  exact SCusp.CuspExist.cusp _ (NeZero.pos m)

public theorem limitMult [HaveUnipotentDHaar ℚ] [HaveCuspDecomp] [HasFiniteVolume]
    [SCusp.CuspExist] : LimitMult := by
  refine Limit.limitMult_of_inputs {
    discrete := Limit.discrete_of (fun _ ↦ finite_preimage_rat) detNorm_rat
    right φ h g := (autoMeasure_right h.continuous.stronglyMeasurable
      h.rational h.split_inv g).integral_eq
    finite := inferInstance
    pos := inferInstance
    frame := frame
    rad := rad
    aux := ?_
  }
  intro q
  have : SigmaCompactSpace (MGL 2 q.Comp) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  refine ⟨Unimodular.right _, ?_⟩
  obtain ⟨U,χ,hU,_,hχ⟩ := SCusp.CuspExist.test q.Comp 2
  exact ⟨U,hU,χ,hχ⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
