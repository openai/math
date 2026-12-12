module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedCompletion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry

/-!
Solution: completion of a directed union (*Arithmetic estimates* §C.6).
A complete port embeds in an ultralimit in a W-preserving way,
so purity transfers. The explicit limits also follow by continuity.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open Filter
open OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceMetric SurfaceEnergy

universe i u v

variable {ι : Type i} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Nonempty (X j)]
  {Y : Type v} [MetricSpace Y] {F : Flight X} (P : F.Port Y)

include P in
omit [IsDirectedOrder ι] in
private theorem inhabitedPort : Nonempty Y := by
  let j : ι := Classical.ofNonempty
  exact ⟨P j Classical.ofNonempty⟩

omit [∀ j, Nonempty (X j)] in
private theorem approximateTuple {k : Type} [Finite k] (a : k → Y)
    {ε : ℝ} (h : 0 < ε) :
    ∃ (j : ι) (b : k → X j), ∀ l, dist (a l) (P j (b l)) < ε := by
  choose j x hx using fun l => P.approx (a l) h
  obtain ⟨m, hm⟩ := (Set.finite_range j).bddAbove
  refine ⟨m, fun l => F.hop (hm (Set.mem_range_self l)) (x l), ?_⟩
  exact fun l => by rw [P.compat]; exact hx l

variable [∀ j, Space (X j)] [∀ j, WSpace (X j)] [∀ j, CompleteSpace (X j)]
  [∀ j, DiskSpace (X j)] [∀ j, PureSpace (X j)] [CompleteSpace Y] [Space Y] [WSpace Y]

private theorem purity [SweepEstimates.{i, u}] [Spring.{v, max i u}] (hw : ∀ j, WMap (P j)) :
    PureSpace Y := by
  let k : ι := Classical.ofNonempty
  let x : X k := Classical.ofNonempty
  obtain ⟨V, free, j, hj, o, ho⟩ := P.tails x
  have tend : Tendsto (fun l => P (j l) (o l)) V (nhds (P k x)) :=
    tendsto_const_nhds.congr fun l => (ho l).symm
  obtain ⟨_, hi, hf, -⟩ := P.ultra hw hj tend
  have := (SweepEstimates.up V o).pure (agrees_free V o)
  exact Spring.pure hf one_pos (by simp only [hi.dist_eq, one_mul, implies_true])

private theorem limits [SweepEstimates.{i, u}] [Spring.{v, max i u}] [Spring.{u, v}] [Charge.{v}]
    (hw : ∀ j, WMap (P j)) : PoolLimits P := by
  have := inhabitedPort P
  have := purity P hw
  have := P.disk hw
  refine ⟨inferInstance, inferInstance, ?_, ?_, fun a _ h => approximateTuple P a h, ?_, ?_⟩
  · intro f ε h
    obtain ⟨j, g, hg⟩ := (P.maps Circle).approx f h
    exact ⟨j, g, fun z => show dist (f z) ((P.maps Circle j g) z) < ε from
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist z) hg⟩
  · intro f j g d h z hz
    rw [(hw j).fill_map g (P.maps Circle j g) (fun _ => rfl) hz]
    exact (dist_fill_le hz ..).trans ((ContinuousMap.dist_le
      (le_trans dist_nonneg (h 1))).mpr h)
  · intro S _ _ _ _ k _ p hp a j b d h f g hf hg
    exact hf.dist_le hp (hg.map (hw j)) h
  · intro S _ _ _ _ k _ p hp a ε h
    cases nonempty_fintype k
    obtain ⟨δ, hδ, r⟩ := Metric.continuous_iff.mp (Charge.for_fee hp Y).continuous a ε h
    refine ⟨δ, hδ, fun j b h' => ?_⟩
    have e := Spring.scale (hw j) (r := 1)
      (fun x y => by rw [(P.iso j).dist_eq, one_mul]) hp b
    rw [one_pow, one_mul] at e
    rw [← e, dist_comm]
    apply r
    rw [dist_comm]
    exact (dist_pi_lt_iff hδ).mpr h'

public theorem completionPurity_holds [SweepEstimates.{i, u}] [Spring.{v, max i u}] [Spring.{u, v}]
    [Charge.{v}] : Pools.{i, u, v} where
  create P hw := ⟨inhabitedPort P, P.space, P.existsW hw⟩
  limits P hw := limits P hw

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
