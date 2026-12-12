module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DilationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteSubmean

/-!
# Finite pricing
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

open MeshCosts CoverCosts

lemma schedule [CoverEnergyLaws.{1}] [GateAmplification.{1}] [Tablet.{1}] [CostSemicontinuity.{1}]
    [ClosedRealization.{1,1}] [Plate.{1,1}] [PairPricing.{1,1,1}] (Ω : Expo p)
    {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [WSpace X] [Space X] [DiskSpace X] [PureSpace X] : Schedule Ω X where
  primitive hf := hf.primitive
  eq hf _ hB hm := hf.cash_eq hB hm
  nonneg hf := by
    obtain ⟨B,hB,hm⟩ := hf.primitive
    rw [hf.cash_eq hB hm]
    obtain ⟨b,hb⟩ := hf.span
    obtain ⟨_,h⟩ := (CostSemicontinuity.casts Ω b hB hm).bound
    exact (h hf.eqv hb).1
  const x := Tame.cash_const Ω x
  embedding hi hd _ _ _ hf hg := hf.cash_iso hi hd hg
  pair hi hd _ _ _ _ _ hf hg hh := hf.cash_pair hg hi hd hh
  convex {ρ f g} hf hg r := by
    have h : Ω.Tame ρ (fun x => chord (f x) (g x) r) :=
      ⟨hf.finite,hf.maps,chordEquivariant hf.eqv hg.eqv r, Regular.chord hf.span hg.span r⟩
    refine ⟨h, ?_⟩
    obtain ⟨B,hB,hm⟩ := hf.primitive
    rw [hf.cash_eq hB hm, hg.cash_eq hB hm, h.cash_eq hB hm]
    cases Ω with
    | shore _ hp =>
      exact (CoverEnergyLaws.canopy hp hB hf.maps hm hf.finite).convex
        ⟨hf.eqv,hf.span⟩ ⟨hg.eqv,hg.span⟩ _
    | stage hp _ _ _ _ c s q l =>
      obtain ⟨_,bf⟩ := hf.span
      obtain ⟨_,bg⟩ := hg.span
      exact (GateAmplification.glows hp hf.finite hB ⟨hf.maps,hm⟩ c s q l).convex hf.eqv bf hg.eqv bg r
  center {ρ u} hu hs := by
    obtain ⟨b,hb⟩ := hs
    have loop := span_loop.mpr hb
    have eqv z := (hu z).eqv
    have h : Ω.Tame ρ (fun x => wCenter (u x)) :=
      ⟨(hu 1).finite,(hu 1).maps,centerEquivariant (hu 1).maps eqv, _, loop.center⟩
    refine ⟨h,?_⟩
    obtain ⟨B,hB,hm⟩ := h.primitive
    rw [h.cash_eq hB hm, show (fun z => Ω.cash (fun x => u x z)) =
      fun z => Ω.J B (fun x => u x z) from funext fun z => (hu z).cash_eq hB hm]
    refine ⟨(CostSemicontinuity.loops (CostSemicontinuity.casts Ω b hB hm) eqv hb
      (fun x => (u x).continuous)).1, ?_⟩
    cases Ω with
    | shore _ hp => exact (CoverEnergyLaws.canopy hp hB h.maps hm h.finite).mean u eqv b hb
    | stage hp _ _ _ _ c s q l =>
      exact (GateAmplification.glows hp h.finite hB ⟨h.maps,hm⟩ c s q l).mean u eqv loop

public theorem FinitePricing.of_prerequisites [CoverEnergyLaws.{1}] [GateAmplification.{1}] [Tablet.{1}] [CostSemicontinuity.{1}]
    [ClosedRealization.{1,1}] [Plate.{1,1}] [PairPricing.{1,1,1}] :
    FinitePricing where
  schedule := by intros; exact Expo.schedule _

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
