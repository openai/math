module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Results
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Actual
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Property
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conductor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Count
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Rate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Tower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.Harmonic.NaturalKernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Axes
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Window
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Bridge
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Done
import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Finish
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Theorem
import OAI.NumberTheory.Langlands.Harmonic.TraceProof
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [Wave K]

/-- Supplements to kernel results. -/
structure Supplement (H : Harmonic K) : Prop where
  tails : Wave.Tails K
  contact : WaveContact K
  prime : PrimeDistribution K
  decomp : Nonempty H.toHilbRep.TimeDecomp
  census (d : H.toHilbRep.TimeDecomp) (q : LieQuotient K) : Census d q
  sharp : Sharp H
  cutoff : Cutoff H

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
open FundamentalCurve
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [Wave K] [FullLocal K]

structure Summary (H : Harmonic K) : Prop where
  results : Results H
  conductor : Nuc.ConductorClaim K
  weight : Nuc.WeightPrime K
  sampling : Sampling.Actual H.toHilbRep
  supplement : Zoom.Supplement H

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Tower
open _root_.MeasureTheory FundamentalCurve Wave FundamentalCurve.Tower

theorem realizes_nontrivial {K : Type} [Group K] [TopologicalSpace K]
    [MeasurableSpace K] [Wave K] [Wave.Laws K]
    (V : HilbRep (TimeGroup K)) [Realizes V] : Nontrivial V := by
  let ρ : UDual K := 1
  have : (freq ρ).support.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (Measure.support_eq_empty_iff.not.mpr (Wave.Laws.freq_ne_zero ρ))
  obtain ⟨t, ht⟩ := this
  let m : TimeMode K := (ρ, t)
  have hm : 0 < (decomp V).mult m := by
    have : 0 < ((decomp V).mult m : ENNReal) := by
      rw [← freq_eq_mult]
      exact zero_lt_one.trans_le ((Wave.Laws.spectral.bound ρ).lower _ ht)
    exact_mod_cast this
  have : Nontrivial m.Space := FRep.Simple.nontrivial ρ.simple
  exact ((decomp V).emb ⟨m, 0, hm⟩).injective.nontrivial

variable [HaveHarmonic] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem ground_eq : land T.K = (Level.full : T.Level).ground := rfl

open Zoom

theorem package [HaveTails] [TraceAPI] (H : Harmonic T.K) [Realizes H.toHilbRep]
    [(Level.full : T.Level).ground.DivPull]
    [H.NaturalKernel (Level.full : T.Level).ground (Level.full : T.Level).divDegC]
    (cal : Reg.Calibrated T.K) :
    Summary H := by
  have w := Wave.Laws.basic (K := T.K)
  have m := Reg.archMass T.K
  have := localReg m
  have := realizes_nontrivial H.toHilbRep
  have := HaveHarmonic.law T H

  -- Natural model and cutoff
  have : (land T.K).DivPull := by rw [ground_eq]; infer_instance
  have g : Geometry H :=
    { mixed := H.mixedTrace
      natural := fun f => by
        rw [degree T]
        exact Harmonic.natural_kernel (Level.full : T.Level).ground H
          (Level.full : T.Level).divDegC f }
  have sup : Supplement H := by
    let d := Wave.decomp H.toHilbRep
    have c d q : Census (H := H.toHilbRep) d q :=
      census d q (window d q) (cube _)
    have h := sharp _ d (c d)
      transfer
      (fun _ => burst (ballRate _) (spinLaw _))
    exact ⟨inferInstance, inferInstance, inferInstance, ⟨d⟩, c, h, cutoff h⟩

  -- Calibration via transverse + cutoff; then regularized and nuclear results
  have := Zoom.absolute g sup.cutoff m w cal
  have := SU2.probability_poissonMeasure (Set.right_mem_Icc.mpr zero_le_one)
  have e := Energy.estimates m w
  have n := Nuc.conductor e
  have p : Package H :=
    { nontrivial := inferInstance
      div := inferInstance
      geometry := g
      calibration := calibration H
      nuc := Nuc.conclusion m n.moderate H
      expansion := inferInstance }
  exact ⟨p.results, n, Nuc.weightPrime e w, Sampling.actual e n.moderate H.toHilbRep, sup⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Tower
