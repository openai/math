module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.InvariantNets

/-!
# Recovery (*Arithmetic estimates* §C.9)

Sample, solve, fill. Inherited symmetries can include locally constant
target actions (for example on different components).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] {H : Subgroup (S ≃ₜ S)}

theorem Crew.frequent (hc : Crew H) (ht : Tame S) {E : Set S} (he : E.Finite) :
    ∃ A : ℝ, 0 < A ∧ ∃ᶠ d in drip S A,
      Loaded d.P ∧ (∀ g ∈ H, Invariant d.P g) ∧
      ∀ i, Disjoint E ((d.P i).add widening).disk := by
  obtain ⟨A, ha, f⟩ := hc.array ht E he
  refine ⟨_, zero_lt_one.trans_le (ha.trans (loose_ge A)),
    frequently_comap.mpr (Eventually.frequently ?_)⟩
  filter_upwards [f, tiny_ok A] with h ⟨ι, fin, P, n, l, inv, dis, _⟩ ok
  exact ⟨⟨h, ι, fin, P, stipple_of_either ok (.inl n)⟩, rfl, l, inv, dis⟩

end

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] {H : Subgroup (S ≃ₜ S)}
  {ι : Type} [Finite ι] {P : ι → Port S}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [Nonempty X] [DiskSpace X]
  {f : S → X}

theorem equivariant [Water.{u}] (hc : Crew H)
    (hp : Legal P) (hl : Loaded P) (inv : ∀ g ∈ H, Invariant P g)
    {u : S → X} (hu : Filled P (sample P f) u)
    (g : S ≃ₜ S) (hg : g ∈ H) (a : S → X → X)
    (ha : IsLocallyConstant a) (w : ∀ z, WMap (a z)) (eq : ∀ z, f (g z) = a z (f z)) (x : S) :
    u (g x) = a x (u x) := by
  have twisted := (Water.supply hp X).twist hu ha w
  refine Filled.unique ?_ hp twisted (hl x)
    (f := u ∘ g)
  constructor
  · exact hu.continuous.comp g.continuous
  · intro i y hy
    obtain ⟨j, e, d⟩ := inv g hg i
    exact (hu.eq j (d ▸ mem_image_of_mem g hy)).trans
      ((congrArg f e.symm).trans (eq _))
  · refine hu.weakHarmonic.comp_hol (fun y _ => hc.hol g hg y) fun y hy =>
      mem_ocean.mpr fun i hi => ?_
    obtain ⟨j, -, d⟩ := inv g⁻¹ (H.inv_mem hg) i
    exact mem_ocean.mp hy j (d ▸ ⟨g y, hi, g.symm_apply_apply y⟩)

variable [PureSpace X]

theorem recover [Stock] [Water.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}]
    (hc : Crew H) (hf : Hold f) :
    ∃ u : ℕ → S → X, (∀ n, Lip (u n)) ∧
      TendstoUniformly u f atTop ∧ Tendsto (fun n => cost (u n)) atTop (𝓝 (cost f)) ∧
      ∀ g ∈ H, ∀ a : S → X → X, IsLocallyConstant a → (∀ z, WMap (a z)) →
        (∀ z, f (g z) = a z (f z)) → ∀ n z, u n (g z) = a z (u n z) := by
  let := reference S
  obtain ⟨A, ha, freq⟩ := hc.frequent (tame S) finite_empty
  have : (drip S A).IsCountablyGenerated := by unfold drip; infer_instance
  obtain ⟨d, tends, good⟩ := exists_seq_forall_of_frequently freq
  let w := fun n => Water.supply (d n).legal X
  have sol := fun n => (w n).solve (sample (d n).P f)
  refine ⟨_, fun n => (w n).lip (sol n), ?_, ?_,
    fun g hg a h w eq n =>
      equivariant hc (d n).legal (good n).1 (good n).2.1 (sol n) g hg a h w eq⟩
  · refine Metric.tendstoUniformly_iff.mpr fun ε e => ?_
    filter_upwards [tends.eventually (drip_uniform (tame S).tape hf.continuous ha e)]
      with n h x
    rw [dist_comm]
    exact h (sol n) x
  · refine ((drip_tendsto (tame S) hf A).comp tends).congr (fun n => ?_)
    exact (SurfaceCosts.temper.filled (d n).legal (sol n)).symm

end

theorem Spray.of_prerequisites [Stock] [Water.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}] :
    Spray.{u} where
  array ht _ hc E he := by
    obtain ⟨A, _, h⟩ := hc.array ht E he
    refine ⟨A, ?_⟩
    filter_upwards [h] with x ⟨ι, fin, P, n, l, inv, dis, _⟩
    exact ⟨ι, fin, P, n, l, inv, dis⟩
  recover hc _ hf := by
    obtain ⟨u, l, t, c, eq⟩ := FieldRecovery.recover hc hf
    exact ⟨u, l, t, c, fun g hg a _ w =>
      eq g hg (fun _ => a) (IsLocallyConstant.const _) (fun _ => w)⟩

/-- Replacing any collection of holes by any holes inside, even on the rim,
doesn't increase fee (*Arithmetic estimates* text after local minimality). -/
theorem replace_fee [Water.{u}] [SurfaceCosts.{u}] [Charge.{u}]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {ι κ : Type} [Finite ι] [Finite κ] {P : ι → Port S} {Q : κ → Port S}
    (hp : Legal P) (hq : Legal Q) (k : κ → ι) (sub : ∀ j, (Q j).disk ⊆ (P (k j)).disk)
    (a : ι → X) :
    fee Q (a ∘ k) ≤ fee P a := by
  have sol := (Water.supply hp X).solve a
  have hold := ((Water.supply hp X).lip sol).hold
  rw [← ENNReal.ofReal_le_ofReal_iff ((Charge.for_fee hp X).nonneg a),
      ← SurfaceCosts.temper.filled hp sol]
  exact SurfaceCosts.temper.fee_le hq hold _ fun j => (sol.eq (k j)).mono (sub j)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
