module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open UL

theorem Lake.of_prerequisites.{u} [Spring.{u,u}] [SweepEstimates.{u,u}] : Lake.{u} := by
  classical
  constructor
  intro X _ _ _ _ _ h
  rcases isEmpty_or_nonempty X with he|hne
  · constructor
    intro h
    exact isEmptyElim h.some
  let x₀ := hne.some
  let l := (atTop : Filter (Finset X)) ×ˢ (atTop : Filter ℕ)
  let U := Ultrafilter.of l
  have tf : Tendsto (fun p : Finset X × ℕ => p.1) U atTop := tendsto_fst.mono_left (Ultrafilter.of_le l)
  have ts : Tendsto (fun p : Finset X × ℕ => p.2) U atTop := tendsto_snd.mono_left (Ultrafilter.of_le l)
  have : Free U := ⟨_,ts⟩
  choose A W V c d pure using fun i : Finset X × ℕ =>
    h (insert x₀ (i.1 : Set X)) (i.1.finite_toSet.insert x₀) (1/(i.2+1:ℝ)) (by positivity)
  let := fun i => (W i).space
  have := fun i => (V i).space
  have := fun i => (c i).completeSpace_coe
  have : ∀ i, DiskSpace (A i) := fun i => (W i).disk

  have : ∀ i, Nonempty (A i) := fun i => by
    obtain ⟨y, hy,-⟩ := d i x₀ (mem_insert _ _)
    exact ⟨⟨y, hy⟩⟩
  have app (x : X) : ∃ y : ∀ i, A i, Tendsto (fun i => (y i).val) U (𝓝 x) := by
    have e : ∀ᶠ i in (U : Filter _), ∃ y : A i, dist y.val x ≤ 1/(i.2+1:ℝ) := by
      filter_upwards [tendsto_atTop.mp tf {x}] with i hi
      obtain ⟨y,hy,e⟩ := d i x (.inr (hi (Finset.mem_singleton_self x)))
      exact ⟨⟨y,hy⟩, (dist_comm ..).le.trans e.le⟩
    obtain ⟨y,hy⟩ := ev_choice e
    exact ⟨y,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      hy (tendsto_one_div_add_atTop_nhds_zero_nat.comp ts))⟩
  choose p tp using app
  let o := p x₀
  have := (SweepEstimates.up U o).pure (agrees_free U o)
  have near (x) : Near U (p x) o := .of_tendsto ((tp x).dist (tp x₀))
  choose f tf' using fun x => (near x).lim
  have hf : Isometry f := .of_dist_eq fun x y =>
    tendsto_nhds_unique ((tf' x).dist (tf' y)) ((tp x).dist (tp y))
  refine Spring.pure (f := f) ⟨hf.continuous, ?_⟩ zero_lt_one
    (fun x y => by rw [hf.dist_eq,one_mul])
  intro a b hab
  obtain ⟨v,hv⟩ := exists_limC b
  let w (i) : C(Circle,X) := ⟨_, continuous_subtype_val.comp (v i).continuous⟩
  have tw : Tendsto w U (𝓝 a) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    simp_rw [ContinuousMap.dist_lt_iff he]
    refine compact_test fun y z hy => ?_
    have e := (tf' (a z)).dist (hv hy)
    rw [hab, dist_self] at e
    have k : Tendsto (fun i => w i (y i)) U (𝓝 (a z)) := (tp _).congr_dist e
    exact (k.dist ((a.continuous.tendsto z).comp hy)).eventually_lt_const (by simpa)
  have tl := (tp (wCenter a)).dist ((continuous_wCenter.tendsto a).comp tw)
  apply dist_eq_zero.mp
  rw [dist_self] at tl
  exact tendsto_nhds_unique ((tf' _).dist hv.wCenter) tl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
