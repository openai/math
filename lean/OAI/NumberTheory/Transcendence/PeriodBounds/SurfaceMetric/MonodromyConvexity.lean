module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.AdmissibleCenters
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Budget
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LoopCutProof

/-!
# Convexity for finite monodromy

Proof by cutoff as in *Arithmetic estimates* §C.10. Transfer the W mean inequality
similarly, using the cutoff on a space of loops and dominated
convergence.

Includes adaptations of the transfer argument in
`PeriodBounds.SurfaceEnergy.CoverCosts.SubmeanTransfer`. Also see the related applications in
`PeriodBounds.StateSpace.Beta.PricingProof` and `PeriodBounds.StateSpace.Beta.FiniteProof`.

We use the stronger `LoopCut` result.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped ENNReal OAI.Analysis.Harmonic

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval

universe u

section

variable {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [Space X]
    {ρ : deck p →* (X ≃ᵢ X)}

namespace Roof

lemma loop [Hull] [Lub] [Hoist]
    (hc : Coast g p) (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
    (f : U → C(Circle, X)) (hf : ∀ z, Equivariant ρ (fun x => f x z))
    {d : Depth S} (hs : d.Span g p f) :
    ∃ F, r.Approx g f F := by
  have := hc.reg.connected
  obtain ⟨o⟩ : Nonempty U := inferInstance
  have := hc.reg.base_connected
  have := LoopCut.of_prerequisites.{u}
  obtain ⟨_,F,hF,_⟩ := LoopCut.spray hc r hk f hf
    ((Depth.span_continuousMap hc.reg.cover.isLocalHomeomorph).mp hs) (p o) (f o 1)
  exact ⟨F,hF⟩

variable [MeasurableSpace S] [BorelSpace S]
    [WSpace X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
    [FieldRecovery.SurfaceCosts.{u}] [Nets.{u}]
    {B : Form X}

lemma convex [Heat.Window.{u}]
    (hc : Coast g p) (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
    (hB : B.Valid) (h : ∀ γ, B.MapsTo B (ρ γ))
    ⦃f k : U → X⦄ (hf : Admissible g ρ f) (hk' : Admissible g ρ k) (t : I) :
    B.J p (fun x => chord (f x) (k x) t) ≤ (1 - (t : ℝ)) * B.J p f + (t : ℝ) * B.J p k := by
  have := hc.reg.connected
  have : Nonempty X := Nonempty.map f inferInstance
  obtain ⟨F,hF⟩ := (Nets.find hc hf r hk).simple
  obtain ⟨K,hK⟩ := (Nets.find hc hk' r hk).simple
  have A := Nets.land hc hB h hf hF
  have L := Nets.land hc hB h hk' hK
  have M := Nets.land hc hB h (Heat.Window.chord_adm hc hf hk' t)
    ((hF.pair hK).post (Expo.short_chord t))
  have hd : 0 < (Nat.card (deck r.b) : ℝ) := by exact_mod_cast Nat.card_pos
  refine le_of_mul_le_mul_left ?_ hd
  refine (le_of_tendsto_of_tendsto' M.real
    ((A.real.const_mul (1 - (t : ℝ))).add (L.real.const_mul (t : ℝ))) (fun n => ?_)).trans_eq (by ring)
  -- ENNReal conversion as in CoverCosts.SurfaceProof.
  have cv := FieldRecovery.SurfaceCosts.temper.convex (hF.lip n).hold (hK.lip n).hold t
  have m₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - (t : ℝ))) (A.lt_top n).ne
  have m₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (t : ℝ))) (L.lt_top n).ne
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨m₁, m₂⟩) cv
  rwa [ENNReal.toReal_add m₁ m₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), ENNReal.toReal_ofReal t.2.1] at b

lemma mean [Hull] [Lub] [Hoist] [MeshCosts.Wash.{u}] [FieldRecovery.ExistenceOfSamples.{u}]
    (hc : Coast g p) (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
    (hB : B.Valid) (w : ∀ γ, WMap (ρ γ)) (h : ∀ γ, B.MapsTo B (ρ γ))
    (f : U → C(Circle, X)) (hf : ∀ z, Equivariant ρ (fun x => f x z))
    (d : Depth S) (hs : ∀ z, d.Span g p (fun x => f x z)) :
    Integrable (fun z => B.J p (fun x => f x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    B.J p (fun x => wCenter (f x)) ≤ ∫ z, B.J p (fun x => f x z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  have := hc.reg.connected
  have := hc.reg.base_connected
  have : Nonempty X := Nonempty.map (fun x => f x 1) inferInstance
  have hd : 0 < (Nat.card (deck r.b) : ℝ) := by exact_mod_cast Nat.card_pos
  have hs' : d.Span g p f :=
    (Depth.span_continuousMap hc.reg.cover.isLocalHomeomorph).mpr hs
  have adm : Admissible g ρ (wCenter ∘ f) :=
    admCenter hc.reg w f hf d hs
  obtain ⟨F,hF⟩ := r.loop hc hk f hf hs'
  have center := (Nets.land hc hB h adm (hF.post lipschitz_wCenter)).real
  have at_z (z : Circle) :
      r.Approx g (fun x => f x z) (fun n x => F n x z) := by
    -- As MeshCosts.GlowTool eval_lip
    refine hF.post (m := fun v => v z) (C := 1) (.of_dist_le_mul fun x y => ?_)
    simpa using ContinuousMap.dist_apply_le_dist (f := x) (g := y) z
  obtain ⟨b,hb⟩ := hF.span
  obtain ⟨M,fin,bound⟩ := r.cost_bound hc hB b
  let c n z := cost (fun x => F n x z)
  let j z := (Nat.card (deck r.b) : ℝ) * B.J p (fun x => f x z)
  have lim (z) : Tendsto (fun n => (c n z).toReal) atTop (𝓝 (j z)) :=
    (Nets.land hc hB h ⟨hf z, d, hs z⟩ (at_z z)).real
  have dom (n z) : c n z ≤ M :=
    bound _ ((at_z z).lip n)
      ((Depth.span_continuousMap hc.reg.cover.isLocalHomeomorph).mp (hb n) z)
  have nbound n z : ‖(c n z).toReal‖ ≤ M.toReal := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono fin.ne (dom n z)
  -- Measurability and ENNReal conversion as in CoverCosts.SurfaceProof.
  have meas (n) : Measurable (c n) := by
    let flip : C(Circle × r.cap.X, X) :=
      ⟨fun x => F n x.2 x.1, by have := (hF.lip n).hold.continuous; fun_prop⟩
    exact (FieldRecovery.ExistenceOfSamples.lsc.comp flip.curry.continuous).measurable
  have mj : Measurable j := measurable_of_tendsto_metrizable
    (fun n => (meas n).ennreal_toReal) (tendsto_pi_nhds.mpr lim)
  have int : Integrable j OAI.Analysis.Harmonic.circleMeasure :=
    Integrable.of_bound mj.aestronglyMeasurable _
      (.of_forall fun z => le_of_tendsto' (lim z).norm (fun n => nbound n z))
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hd.ne') _).mp int,
    le_of_mul_le_mul_left ?_ hd⟩
  rw [← integral_const_mul]
  have tends : Tendsto (fun n => ∫ z, (c n z).toReal ∂OAI.Analysis.Harmonic.circleMeasure)
      atTop (𝓝 (∫ z, j z ∂OAI.Analysis.Harmonic.circleMeasure)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n => (meas n).ennreal_toReal.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (nbound n)) (.of_forall lim)
  refine le_of_tendsto_of_tendsto' center tends (fun n => ?_)
  have ic : (∫⁻ z, c n z ∂OAI.Analysis.Harmonic.circleMeasure) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ => M) (dom n))
    simpa using fin
  rw [integral_toReal (meas n).aemeasurable (.of_forall (fun z => (dom n z).trans_lt fin))]
  exact ENNReal.toReal_mono ic (FieldRecovery.SurfaceCosts.temper.mean _ (hF.lip n).hold)

end Roof

end

public theorem CoverEnergyLaws.of_prerequisites
    [Hull] [Hoist] [Lub] [Nets.{u}] [MeshCosts.Wash.{u}]
    [Heat.Window.{u}] [FieldRecovery.SurfaceCosts.{u}] [FieldRecovery.ExistenceOfSamples.{u}] :
    CoverEnergyLaws.{u} where
  canopy {S} _ _ _ _ _ {T} _ _ _ {g p X} _ _ _ _ _ _ {B ρ} hc hB w h hfin := by
    have : Finite ρ.range := hfin.to_subtype
    -- As in TrivializationEstimates.
    obtain ⟨r,ker⟩ := Hoist.kernel_roof hc.reg hc.hol (Lub.sound hc).cap ρ.ker
      inferInstance inferInstance
    exact ⟨r.convex hc ker.le hB h, r.mean hc ker.le hB w h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
