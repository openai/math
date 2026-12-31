module

import OAI.NumberTheory.Langlands.UOpsOps
public import OAI.NumberTheory.Langlands.Divisor
public import OAI.NumberTheory.Langlands.UDual.FlowCasimir
public import OAI.NumberTheory.Langlands.LocalEulerFactors
public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.HeckeLFunctions.UniformMultiplicity
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.TimeMultLemmas

/-! W eigenspaces and additional spectral mode laws, for use with `Grand`. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open FundamentalCurve Wave HeckeLFunctions Complex

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] (H : Harmonic K)
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

structure FlowModes : Prop where
  poles (X : URep (ZF K ι)) (t : ℝ) : X.cl.dual.timeMult t = X.cl.timeMult (-t)
  spaces (X : URep (ZF K ι)) (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A]
      (hu : A.Unitary) (he : A.parameter hu = X.cl.dual) (d) (t : ℝ) :
    (H.flow d (KF K ι) A).lineDim (Harmonic.weight d) t =
      if d = 1 then H.twistedMult (KF K ι) X t else X.cl.dual.timeMult (-t)
  reflect (X Y : URep (ZF K ι)) (e : Y.cl = X.cl.dual) :
    Y.cl.dual.euler = X.cl.dual.euler.bar ∧
    Y.cl.dual.euler.completedCentered = X.cl.dual.euler.completedCentered.conjugate ∧
    ∀ t, H.twistedMult (KF K ι) Y t = H.twistedMult (KF K ι) X (-t)
  translate (X Y : URep (ZF K ι)) (a : ℝ)
      (e : Y.cl.dual.toParam = X.cl.dual.toParam.twist (I * a)) :
    Y.cl.dual.euler = X.cl.dual.euler.translate (I * a) ∧
    Y.cl.dual.euler.completedCentered =
      MerUnits.const (X.cl.dual.euler.conductorUnit (I * a))⁻¹ *
        X.cl.dual.euler.completedCentered.translate (I * a) ∧
    ∀ t, H.twistedMult (KF K ι) Y t = H.twistedMult (KF K ι) X (t + a)
  conductor {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] (π : ZF K ι →ₜ* G) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : UDual G,
      Real.log (ρ.val.comp π).dual.euler.conductor ≤ C * ρ.dim
  uniform {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] (π : ZF K ι →ₜ* G)
      {κ : Type} [Fintype κ] (b : Module.Basis κ ℝ (LieAlg G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (X : URep (ZF K ι)) (c : ℝ),
      X.cl = ρ.val.comp π → ρ.Eigen b c → ∀ (T : ℝ) (s : Finset ℝ),
      (∀ t ∈ s, |t - T| ≤ 1) →
      (∑ t ∈ s, (H.twistedMult (KF K ι) X t : ℝ)) ≤ C * ρ.dim * Real.log (2 + c + |T|)

open EulerData URep.Class

variable [EulerBounds K] [HarmonicLaw H.toHilbRep]

private lemma tm_eq (h : SpectralAnalyticTheorem) (X : URep (ZF K ι)) (t : ℝ) :
    (H.twistedMult (KF K ι) X t : ℤ) =
    X.cl.dual.euler.completedCentered.ord (1/2 + I * t) := by
  rw [(HarmonicLaw.analytic H.toHilbRep h X).ord_centered]
  simp [signedSpectrum]

theorem flowModes [FullLocalBasic K] [MeasurableSpace K] [Wave K]
    [MassLaws H] [UniformLaw K] [ParamFamily.EulerTheory]
    (h : SpectralAnalyticTheorem) : FlowModes H ι where
  poles X t := X.cl.timeMult_dual t
  spaces X A _ hu he d t := by
    split
    · subst d
      have h1 := H.middle_freq _ A hu t
      rw [he, dual_dual] at h1
      have h2 := (H.twistedFrom_mass _ X t).eq_mass
      exact_mod_cast (h1.symm.trans h2.symm)
    · rw [H.even_dim _ _ hu _ ‹_›, he]
  reflect X Y e := by
    have hc := (HarmonicLaw.analytic H.toHilbRep h X).continuation
    have h1 : Y.cl.dual.euler = X.cl.dual.euler.bar := by
      rw [e, euler, toParam_dual,
        Param.fullEuler_dual _ X.cl.dual.unitary_toParam]
    have h2 := h1 ▸ hc.completedCentered_bar
    refine ⟨h1, h2, fun t => ?_⟩
    apply Int.ofNat_inj.mp
    rw [tm_eq H ι h, tm_eq H ι h, h2]
    simp [map_ofNat]
  conductor π := uniform_log_conductor π
  uniform π _ _ b := uniform_multiplicity_basis H.toHilbRep π b
  translate X Y a e := by
    have hc := (HarmonicLaw.analytic H.toHilbRep h X).continuation
    have h1 : Y.cl.dual.euler = X.cl.dual.euler.translate (I * a) := by
      rw [euler, e, Param.fullEuler_twist]
    have h2 := hc.completedCentered_translate (I * a)
    rw [← h1] at h2
    refine ⟨h1, h2, fun t => ?_⟩
    apply Int.ofNat_inj.mp
    rw [tm_eq H ι h, tm_eq H ι h, h2]
    simp [mul_add, add_assoc]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
