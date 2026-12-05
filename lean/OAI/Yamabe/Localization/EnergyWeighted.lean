module

public import OAI.Yamabe.Localization.EnergyDensity
public import OAI.Yamabe.Localization.GeometricBounds
public import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Monopole.OrbitDistances
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Continuity of cutoff observables
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.OrbitDistance

open Manifolds Monopole Filter Set Topology
open scoped Yamabe.NormedInstances

venues X E

variable {Y : Type} [TopologicalSpace Y] [Space Y]
variable {o : Orientation X} {B : Bundle X SpinGaugeGroup}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] [RegularModel X ⊤] in
public theorem weighted_fam
    {b : Y → HybridGeometry X} {q : Y → Equation X} {z : Y → Configuration X}
    (hb : HybridGeometry.RegularFamily o b) (hq : Equation.RegularFamily B.rotationBundle q)
    (ho : ∀ y, (q y).solderForm.orient = o) (hg : ∀ y, (q y).metric = (b y).g)
    (hB : B.Regular ⊤)
    (hz : (B.positiveSpinors.pull Prod.snd).SmoothSection 0 (fun p => (z p.1).v p.2))
    (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ u v, f (0, u, v) = 0) :
    Continuous (fun p : Y × X =>
      f ((b p.1).energyCutoff p.2,
        ((b p.1).kahlerData p.2).distRegularOrbit ((q p.1).solderForm p.2) ((z p.1).v p.2),
        ((b p.1).kahlerData p.2).distCalibratedOrbits ((q p.1).solderForm p.2) ((z p.1).v p.2))) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨y, x⟩
  by_cases h : 0 < (b y).σ x
  · have valid : TwistedAlmostKahler.FrameValidity o (fun t => (q t).solderForm.metric) (fun t => (b t).kahlerData) y x := by
      rw [show (fun t => (q t).solderForm.metric) = fun t => (b t).g from funext hg]
      exact hb.almostKahler h
    have solder : B.rotationBundle.SolderFamilyAt ⊤ (fun t => (q t).solderForm) y x := hq.solder y x (mem_univ x)
    have hov : ∀ᶠ p : Y × X in 𝓝 (y, x), o p.2 = (q p.1).solderForm.orient p.2 :=
      Eventually.of_forall fun p => by rw [ho]
    have hr := valid.continuousAt_distRegularOrbit hov (hB x) solder (hz _)
    have ha := valid.continuousAt_distCalibratedOrbits hov (hB x) solder (hz _)
    exact hf.continuousAt.comp
      (hb.energyCutoff.continuous.continuousAt.prodMk (hr.prodMk ha))
  · have hlo : (b y).σ x < 0.6 := (not_lt.mp h).trans_lt (by norm_num)
    have hev : ∀ᶠ p : Y × X in 𝓝 (y, x), (b p.1).σ p.2 < 0.6 :=
      hb.σ.continuous.continuousAt.eventually (gt_mem_nhds hlo)
    apply ContinuousAt.congr (continuousAt_const (y := (0 : ℝ)))
    filter_upwards [hev] with p hp
    rw [HybridGeometry.energyCutoff_zero hp.le, hf0]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
public theorem weighted
    {b : HybridGeometry X} {q : Equation X} {z : Configuration X}
    (hb : b.Regular o) (hq : q.RegularBackground B.rotationBundle)
    (ho : q.solderForm.orient = o) (hg : q.metric = b.g)
    (hB : B.Regular ⊤)
    (hz : B.SmoothConfig ⊤ z)
    (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ u v, f (0, u, v) = 0) :
    Continuous (fun x =>
      f (b.energyCutoff x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x), (b.kahlerData x).distCalibratedOrbits (q.solderForm x) (z.v x))) := by
  exact
    (weighted_fam (Y := ℝ) (z := fun _ => z) hb.const
      (hq.regularFamily_aux hB.rotationBundle) (fun _ => ho) (fun _ => hg) hB
      ((hz.v.of_le le_top).pull smooth_snd) f hf hf0).comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

end Yamabe.Localization.Energy.OrbitDistance

end

end OAI
