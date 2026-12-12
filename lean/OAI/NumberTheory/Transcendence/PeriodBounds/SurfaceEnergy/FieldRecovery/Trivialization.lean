module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Similarity and change of trivialization

For §C of *Arithmetic estimates*, including postcomposition to a
different target.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u v

theorem Crew.bot (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] :
    Crew (S := S) ⊥ where
  fin := finite_singleton _
  hol g h := by
    have e : g = 1 := h
    rw [e]
    exact fun x => contMDiffAt_id

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]

/-- Similarity rule (allowing zero scale as well). -/
theorem cost_similarity [Spring.{u,v}]
    (f : S → X)
    (a : X → Y) (r : ℝ) (hr : 0 ≤ r)
    (hd : ∀ x y, dist (a x) (a y) = r * dist x y) (hw : WMap a) :
    cost (a ∘ f) = ENNReal.ofReal (r ^ 2) * cost f := by
  have he (x y) : edist (a x) (a y) = ENNReal.ofReal r * edist x y := by
    rw [edist_dist, hd, edist_dist, ENNReal.ofReal_mul hr]
  have he' (s : Set X) : ediam (a '' s) = ENNReal.ofReal r * ediam s := by
    simp only [ediam, iSup_image, he, ENNReal.mul_iSup]
  have dp (s : Set S) :
      diam ((a ∘ f) '' s) ^ 2 = r ^ 2 * diam (f '' s) ^ 2 := by
    rw [diam, image_comp, he', ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, mul_pow, diam]
  simp only [cost, ENNReal.mul_iSup]
  refine iSup_congr fun ι => iSup_congr fun _ => iSup_congr fun P => iSup_congr fun hp => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show sample P (a ∘ f) = a ∘ sample P f from rfl,
    Spring.scale hw hd (hp.puff_base widening_pos.le)]
  congr 1
  simp_rw [penalty, dp, tsum_mul_left]
  ring

theorem zero_if_liquid [SurfaceCosts.{u}] {f : S → X} (h : WeakHarmonic f univ) :
    cost f = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let P : Empty → Port S := Empty.elim
  have hp : Legal P := ⟨fun i => i.elim, fun {i} => i.elim⟩
  refine (SurfaceCosts.temper.filled hp
    ⟨continuousOn_univ.mp h.continuousOn, fun i => i.elim, h.mono (subset_univ _)⟩).trans
    ((SurfaceCosts.temper.filled hp (filled_const x)).symm.trans (SurfaceCosts.temper.const x))

theorem zero_if_locally_constant [SurfaceCosts.{u}] {f : S → X} (h : IsLocallyConstant f) :
    cost f = 0 :=
  zero_if_liquid (.of_locally h.continuous.continuousOn fun x _ =>
    ⟨_, h.eventually_eq x,
      (WeakHarmonic.const (f x)).congr fun _ he => he⟩)

section HoldWrapper
variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    {Z : Type u} {Z' : Type v} [PseudoMetricSpace Z] [PseudoMetricSpace Z']

theorem hold_isometry {f : T → Z} (hf : Hold f) (a : T → Z → Z')
    (ha : IsLocallyConstant a) (iso : ∀ z, Isometry (a z)) :
    Hold fun z => a z (f z) := by
  intro t z hz
  obtain ⟨K, r, p, _, n, h⟩ := hf t z hz
  refine ⟨K, r, p, _, inter_mem n ((t.continuousAt hz).eventually (ha.eventually_eq _)), ?_⟩
  rintro x ⟨hx, (ex : a (t x) = _)⟩ y ⟨hy, (ey : a (t y) = _)⟩
  rw [Function.comp_apply, Function.comp_apply, ex, ey, iso]
  exact h _ hx _ hy

end HoldWrapper

/-- Locally constant isometries give a simple clef. -/
theorem static_clef
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    {Z : Type u} {Z' : Type v} [MetricSpace Z] [MetricSpace Z']
    [Space Z] [WSpace Z] [WSpace Z']
    {Ω : (ι : Type) → [Finite ι] → (ι → Port T) → Prop}
    {f f' : T → Z} {g g' : T → Z'}
    {U : Set T} (op : IsOpen U) {t : Tile T} (sub : U ⊆ t.target)
    {a : Z → Z'} (iso : Isometry a) (w : WMap a)
    (hf : EqOn g (a ∘ f) U) (hf' : EqOn g' (a ∘ f') U) :
    LocalGauge Ω f f' g g' U (fun _ => a) where
  op := op
  rigid _ hz := ⟨iso, w, (hf hz).symm, (hf' hz).symm⟩
  tests _ _ _ _ _ _ _ trial := by
    obtain ⟨_, h⟩ := trial
    exact (h.weakHarmonic.map w).mono inter_subset_right
  control := ⟨t, sub, 0, 1, one_pos, fun _ _ => HolderWith.const.holderOnWith _⟩

theorem post [SurfaceCosts.{u}] [SurfaceCosts.{v}] [Score.{u,v}]
    {f : S → X} (hf : Hold f)
    (a : S → X → Y) (ha : IsLocallyConstant a)
    (iso : ∀ z, Isometry (a z)) (w : ∀ z, WMap (a z)) :
    cost (fun z => a z (f z)) = cost f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : Hold (fun _ : S => x) :=
    fun _ _ _ => ⟨0, 1, one_pos, _, univ_mem, HolderWith.const.holderOnWith _⟩
  suffices eq : cost (fun z => a z (f z)) + cost (fun _ : S => x) =
      cost (fun z => a z x) + cost f by
    have z : cost (fun z => a z x) = 0 := zero_if_locally_constant (ha.comp (fun k => k x))
    rwa [SurfaceCosts.temper.{u}.const x, z, zero_add, add_zero] at eq
  apply Score.rule (f := fun _ => x) (f' := f) (g := fun z => a z x)
    (g' := fun z => a z (f z)) (Crew.bot S)
  refine ⟨⟨h, hf, hold_isometry h a ha iso, hold_isometry hf a ha iso⟩,
    _, isCompact_univ, by simp, by simp, fun z _ => ?_⟩
  let t := Tile.here z
  refine ⟨t.target ∩ a ⁻¹' {a z}, _, ⟨Tile.mem_here z, rfl⟩,
    static_clef (t.open_target.inter (ha {a z})) inter_subset_left (iso z) (w z) ?_ ?_⟩
  all_goals exact fun y hy => congrFun (show a y = a z from hy.2) _

theorem Arch.of_prerequisites [SurfaceCosts.{u}] [SurfaceCosts.{v}] [Score.{u,v}] [Spring.{u,v}] : Arch.{u,v} where
  post := FieldRecovery.post.{u,v}
  similarity _ _ _ hs := cost_similarity.{u,v} _ _ _ hs.le

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
