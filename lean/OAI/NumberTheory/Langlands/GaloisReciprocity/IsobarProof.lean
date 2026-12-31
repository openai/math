module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible

import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.LocalWeil.ArchTime

/-!
# Normalized reciprocity from raw
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField _root_.Filter GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)} {w : ℤ} {I : Isobar F}

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F}

/-- Unramified LLC compatibility on isobars. -/
class IsobarSatake : Prop where
  unramified {F : Type} [Field F] [NumberField F] (I : Isobar F) :
    ∀ᶠ v in cofinite, I.Unramified v
  iff_unramified {F : Type} [Field F] [NumberField F] (I : Isobar F) (v : FinPlace F) :
    I.Unramified v ↔ (I.params.finite v).Unramified
  satake {F : Type} [Field F] [NumberField F] (I : Isobar F) (v : FinPlace F) :
    I.Unramified v → I.satake v = (I.params.finite v).roots ((WeilDegree.frob _)⁻¹, 1)

section

variable (K e) [HasCoeff K] [ParamCorr K] [IsobarSatake]

lemma isobar_satake_global (I : Isobar F) :
    ∀ᶠ v in cofinite, I.satake v = (I.globalParam K e).gFrobRoots v := by
  filter_upwards [IsobarSatake.unramified I] with v hv
  rw [IsobarSatake.satake _ _ hv, ParamCorr.params K e, Param.gFrobRoots_eq]
  rfl

include K e in
lemma IsobarMatch.unique_of_sm1 [Corr K] [LocSM1 K]
    (hI : IsobarMatch ι X w I) {J : Isobar F} (hJ : IsobarMatch ι X w J) :
    I = J := by
  apply Isobar.globalParam_injective K e
  apply LocSM1.ext
  apply degreeOne_le_cofinite
  filter_upwards [isobar_satake_global K e I, isobar_satake_global K e J,
    hI, hJ] with v h1 h2 h3 h4
  rw [← h1, ← h2, h3, h4]

end

lemma jTrace_twist [LocCompatible K] (P : Param (ZF K e)) (s : ℂ) (v) :
    (P.twist s).jTrace v = P.jTrace v := by
  simp [Param.jTrace, jTraceOf, Param.locInf_twist, Param.char_twist]

variable [PeriodRings] [LocalWDData]

/-- Inputs concerning passage to WD class and normalization. -/
class NormInputs : Prop where
  good {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) (w : ℤ) :
    X.Geometric → ∀ v, X.Good v →
    let P := (normalizedWD ι X w v).toParam
    P.Unramified ∧ P.roots ((WeilDegree.frob _)⁻¹, 1) = normalizedRoots ι X w v
  param {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [TotallyDisconnectedSpace W]
    (D : WD ℂ W) (s : ℂ) : (D.twist s).toParam = D.toParam.twist s
  wd {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [TotallyDisconnectedSpace W]
    (D : WD ℂ W) (P : Param (W × SU2)) (h : D.cl = P.wd) (s : ℂ) :
    (D.twist s).cl = (P.twist s).wd

variable [HasCoeff K] [Corr K] [ParamCorr K] [IsobarSatake]
  [LocCompatible K] [ArchAPI K] [LiftAPI K] [Weak K]
  [ArchMatch K] [FinMatch K] [NormInputs]

/-- Full specification for the normalized coefficient. -/
theorem isobar_spec (hg : X.Geometric) (hw : X.HasWeight ι w)
    (h : I.globalParam K e = (aut K e ι X).twist ((w : ℂ)/2)) :
    IsobarSpec ι X w I := by
  have hc := Isobar.hasCoefficient h
  have hm := Weak.lift K e ι hg
  have hp := ParamCorr.params K e I
  have hu := Isobar.unitary K e I
  rw [h] at hp hu
  have hv (v) : I.params.finite v =
      ((aut K e ι X).locFin v).twist ((w : ℂ)/2) := by
    rw [hp, ← Param.locFin_twist]
    rfl
  have htp (v) : (normalizedWD ι X w v).toParam = I.params.finite v := by
    rw [normalizedWD, NormInputs.param, FinMatch.toParam (K := K) e hg hw, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, htp, ?_, ?_, ?_⟩
  · simpa [hm.satake.dim] using hc.rank
  · simpa [hm.simple_iff] using hc.cuspidal
  · intro v hvg
    have hgood := NormInputs.good ι X w hg v hvg
    rw [htp] at hgood
    have hi := (IsobarSatake.iff_unramified I v).mpr hgood.1
    exact ⟨hi, (IsobarSatake.satake _ _ hi).trans hgood.2⟩
  · intro v
    rw [hp]
    exact hu.comp (locFin K e v)
  · intro v
    rw [hp]
    exact hu.comp (locInf K e v)
  · intro hs v
    rw [normalizedWD, hv]
    exact NormInputs.wd _ _ (FinMatch.actual e ι hg hs v) _
  · intro τ
    rw [hp]
    change ((aut K e ι X).twist _).archWeights _ = _
    rw [Param.archWeights_twist, ArchMatch.angles K e hg hw τ]
    simp [neg_div]
  · intro v hv'
    rw [hp]
    change _ = _ * ((aut K e ι X).twist _).jTrace v
    rw [jTrace_twist]
    exact ArchMatch.signs K e hg hw v hv'

variable [SatakeAPI K]

/-- Normalized match on every arithmetic: any isobar with the
normalized coefficient works at every good place (hence matches).
Given the inputs, that isobar therefore does not depend on the
arithmetic. Conversely the attached coefficient at *any* arithmetic
is given by the normalized aut formula. -/
lemma isobarMatch_iff [LocSM1 K] (hg : X.Geometric) (hw : X.HasWeight ι w) :
    IsobarMatch ι X w I ↔ I.globalParam K e = (aut K e ι X).twist ((w : ℂ)/2) := by
  have ha := Weak.lift K e ι hg
  have hu := (ha.satake.hasWeight_iff _).mpr hw
  obtain ⟨J, hj⟩ := Isobar.exists_globalParam hu
  have hs := isobar_spec hg hw hj
  have hm : IsobarMatch ι X w J := hg.eventually_good.mono fun _ hv => (hs.good hv).2
  exact ⟨fun h => (h.unique_of_sm1 K e hm).symm ▸ hj,
    fun h => (Isobar.globalParam_injective K e (hj.trans h.symm)) ▸ hm⟩

variable (K)
include K

theorem isobarReciprocity_of_inputs [LocSM1 K] : IsobarReciprocity where
  result := by
    intro F _ _ p _ ι X w hg hw
    let e := ClosureHom.of (algebraMap ℚ F)
    have hu := ((Weak.lift K e ι hg).satake.hasWeight_iff _).mpr hw
    obtain ⟨I, hi⟩ := Isobar.exists_globalParam hu
    have hm := (isobarMatch_iff hg hw).mpr hi
    exact ⟨⟨I, hm, fun J hj => IsobarMatch.unique_of_sm1 K e hj hm⟩,
      fun J hj => isobar_spec hg hw ((isobarMatch_iff (K := K) (e := e) hg hw).mp hj)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
