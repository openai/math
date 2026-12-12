module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.TriangleModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Composition
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers

/-!
# Close ClosedRealization using the smooth cutoff theory
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

universe u v

section
variable [ChartedSpace ℂ S] [IsSurface S] [MeasurableSpace S] [BorelSpace S]
  [ChartedSpace ℂ T] [IsSurface T]
  {g : ConformalMetric S} (hp : Coast g p)

def site (r : Roof p) : SetUp where
  C := r.cap.X
  d := Nat.card (deck r.b)

lemma reel_approx [Nets.{u}]
    {N : Subgroup (deck p)} {r : Roof p}
    {X : Type u} [MetricSpace X] [CompleteSpace X] [WSpace X] [Space X]
    {f : T → X} {F : ℕ → r.cap.X → X} (h : r.Approx g f F) :
    Reel (.shore g hp) N (site r) f F := by
  intro ρ cue B hb hi
  have landed := Nets.land hp hb hi ⟨cue.eqv,cue.span⟩ h
  refine ⟨fun n => (h.lip n).hold, ENNReal.toReal_nonneg, ?_⟩
  have pos : 0 < (Nat.card (deck r.b) : ℝ) := by exact_mod_cast Nat.card_pos
  have w := landed.real.div_const (Nat.card (deck r.b) : ℝ)
  rw [mul_div_cancel_left₀ _ pos.ne'] at w
  simpa only [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (landed.lt_top _).ne] using! ENNReal.tendsto_ofReal w

lemma shore_shared [Lub] [Hoist] [Nets.{u}] [Nets.{v}] : Shared.{u,v} (.shore g hp) := by
  intro N hN
  obtain ⟨r,hr⟩ := Hoist.small_roof hp.reg hp.hol (Lub.sound hp).cap N hN
  intro X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ _ _ _ hf hg
  obtain ⟨F,hF⟩ := (Nets.find hp ⟨hf.eqv,hf.span⟩ r (hr.trans hf.kernel)).simple
  obtain ⟨G,hG⟩ := (Nets.find hp ⟨hg.eqv,hg.span⟩ r (hr.trans hg.kernel)).simple
  refine ⟨site r, F, G, reel_approx.{u} hp hF, reel_approx.{u} hp hG, ?_⟩
  intro Z _ _ _ _ _ _ _ i _ hi
  exact reel_approx.{v} hp ((hF.pair hG).post hi)

end

open CoverCosts MeshCosts

public theorem ClosedRealization.of_prerequisites [Lub] [Hoist] [Nets.{u}] [Nets.{v}]
    [Turret] [Buoy.{u}] [Tablet.{u}] [Sealed.{u,u}]
    [Buoy.{v}] [Tablet.{v}] [Sealed.{v,v}] :
    ClosedRealization.{u,v} where
  shared Ω := by
    cases Ω with
    | shore g hp => exact shore_shared.{u,v} hp
    | stage hp M g q ℓ hM hg hq hℓ => exact stage_shared.{u,v} hp M g q ℓ hM hg hq hℓ

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
