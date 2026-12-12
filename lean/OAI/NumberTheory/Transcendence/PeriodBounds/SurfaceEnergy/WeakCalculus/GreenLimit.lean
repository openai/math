module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.GreenPairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.AngularFlux

/-!
# Boundary limit for Green

Using Well's limit facts to pass from the finite-depth
pairing formula.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Real

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {P : ι → SurfaceEnergy.Port S} {a : ι → ℝ} {u : S → ℝ}

lemma Solution.toFilled (hu : Solution P a u) : Filled P a u :=
  ⟨hu.lip.continuous, hu.eq, fun c => real_wHolo_iff.mpr
    ⟨(hu.lip c).continuousOn.mono inter_subset_left,
      (hu.harmonic c).mono interior_subset⟩⟩

section
variable [CompactSpace S] [Finite ι] [MeromorphicJets.ImmersionExistence]

lemma Solution.green_flux (hu : Solution P a u) (hp : Legal P) :
    total u = (∑' i, flux u (P i) (a i) 0) / 2 := by
  obtain ⟨s,hs,leg⟩ := hp.buffer
  have h := Light.lip hu.lip
  rw [eq_div_iff (by norm_num), mul_comm, ← h.paired_self,
    hu.pollen hp h hu.eq hs leg, ← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [rim_real hp hu.toFilled (leg.width hs i)]
  ring

lemma Solution.green_velocity (hu : Solution P a u) (hp : Legal P) (i : ι) (z : Circle) :
    Tendsto (fun s => -a i * ((u ((P i).read s z) - a i) / s))
      (𝓝[>] 0) (𝓝 (force u (P i) (a i) 0 z)) := by
  -- Same specialization and cross calculation as in rim_real.
  refine (hu.toFilled.feels hp i 0 z (r := fun _ => 1)
    (.of_forall fun _ => ⟨one_pos, le_rfl⟩)).congr fun s => ?_
  rw [step_one, chord_one, one_mul]
  simp only [cross, Real.dist_eq, sq_abs]
  ring

end

theorem Green.of_prerequisites [MeromorphicJets.ImmersionExistence] : Green where
  minimum hp _ _ hu _ := hu.minimum hp
  balance hp _ _ hu _ := hu.balance hp
  limit hp _ _ hu _ hn := by
    rw [hu.green_flux hp]
    congr 1
    refine tsum_congr fun i => ?_
    rw [flux]
    congr 1
    exact integral_congr_ae (.of_forall fun z =>
      tendsto_nhds_unique (hu.green_velocity hp i z) (hn i z))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
