module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EquicontinuousLimits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit
open SurfaceEnergy Filter SurfaceMetric Reel UL
open scoped Topology NNReal ENNReal

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]

variable {S : Type} [MetricSpace S]
variable (A : Reel F.sea.Reg) (m : ℕ)
local instance ratFact : Fact (0 < F.ratio) := ⟨F.ratio_pos⟩

private lemma quiet_paint {f : ∀ j, S → F.sea.X j ((A.obj m).obj j)} {C α : ℝ≥0}
    (ha : 0 < α) (hf : ∀ j, HolderWith C α (f j)) :
    Quiet (F.u : Filter _) (fun j => (Zoom.mk ∘ f j : S → F.sea.Stage j (A.obj m))) := by
  have a : 0 < (α : ℝ) := ha
  intro x ε he
  have ht : Tendsto (fun y => F.ratio * ((C : ℝ) * dist y x ^ (α : ℝ))) (𝓝 x) (𝓝 0) := by
    have d : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 (dist x x)) := tendsto_id.dist tendsto_const_nhds
    simpa [Real.zero_rpow a.ne'] using
      ((d.rpow_const (Or.inr a.le)).const_mul (C : ℝ)).const_mul F.ratio
  refine ⟨_, ht.eventually (gt_mem_nhds he), Eventually.of_forall fun j y hy => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hf j).dist_le y x) F.ratio_pos.le) hy

variable {f : ∀ j, S → F.sea.X j ((A.obj m).obj j)} {C α : ℝ≥0}

private lemma paint_holder (hf : ∀ j, HolderWith C α (f j)) {g : S → F.room A}
    (h : ∀ s, F.Paint m (fun j => f j s) (g s)) :
    HolderWith ⟨C / F.unit m, by have := F.unit_pos m; positivity⟩ α g := by
  intro s t
  erw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal <| le_of_tendsto ((h s).dist (h t)) (.of_forall fun j => ?_)
  change _ ≤ (C : ℝ) / F.unit m * _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((hf j).dist_le s t) (F.unit_pos m).le

omit [OriginalSpaceLaws] [Digit] [F.Policy] in
private lemma adjust {B : ℝ} :
    ENNReal.ofReal (shrink m ^ 2) *
      (ENNReal.ofReal (F.ratio ^ 2) * ENNReal.ofReal (F.unit m ^ 2 * B)) =
      ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_assoc, ← mul_pow, ← F.inv_unit,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (F.unit_pos m).ne', one_pow, one_mul]

variable [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] [FieldRecovery.Cloud.{0,1}]
variable {B : ℝ}

private lemma up_cost (a : A.birth ≤ m) {u : S → F.sea.Lake (A.obj m)}
    (hf : ∀ j, Continuous (f j)) (hu : Continuous u)
    (lim : LimC (fun j => Zoom.mk ∘ f j) (o := F.sea.base (A.obj m)) (U := F.u) u)
    (hb : ∀ᶠ j in F.u, cost (f j) ≤ ENNReal.ofReal (F.unit m ^ 2 * B)) :
    cost (put a ∘ u) ≤ ENNReal.ofReal B := by
  rw [FieldRecovery.cost_similarity u _ _ (shrink_pos m).le (Reel.dist_put a) (Reel.wMap_put a),
    ← adjust F m (B := B)]
  apply mul_le_mul' le_rfl
  let : WSpace (UL F.u (F.sea.base (A.obj m))) :=
    inferInstanceAs <| WSpace (F.sea.Lake (A.obj m))
  refine le_trans (FieldRecovery.Cloud.scaled F.u (fun _ => F.ratio) (F.sea.base (A.obj m))
    (F.sea.dew_free (A.obj m)) hf hu lim) ?_
  exact le_of_tendsto (f := fun j => ENNReal.ofReal (F.ratio ^ 2) * cost (f j))
    ((F.u.map _).le_nhds_lim) (hb.mono fun _ => mul_le_mul' le_rfl)

/-- Passing cost to the room. -/
lemma paint_field [PreconnectedSpace S] (a : A.birth ≤ m)
    (ha : 0 < α) (hf : ∀ j, HolderWith C α (f j))
    (x : S) {M : ℝ} (hx : ∀ j, dist (f j x) ((A.obj m).o j) ≤ M)
    (hb : ∀ᶠ j in F.u, cost (f j) ≤ ENNReal.ofReal (F.unit m ^ 2 * B)) :
    ∃ g : S → F.room A,
      HolderWith ⟨C / F.unit m, by have := F.unit_pos m; positivity⟩ α g ∧
      cost g ≤ ENNReal.ofReal B ∧
      ∀ {z : S} {zs : F.J → S}, Tendsto zs F.u (𝓝 z) →
        F.Paint m (fun j => f j (zs j)) (g z) := by
  have q := quiet_paint F A m ha hf
  obtain ⟨u,hu,lim⟩ := q.exists_limC (o := F.sea.base (A.obj m)) <|
    q.near (x := x) ⟨F.ratio * M,
      .of_forall fun j => mul_le_mul_of_nonneg_left (hx j) F.ratio_pos.le⟩
  let u' : S → F.sea.Lake (A.obj m) := u
  exact ⟨put a ∘ u',
    paint_holder F A m hf (fun z => ⟨a,_,lim.point z,rfl⟩),
    up_cost F A m a (fun j => (hf j).continuous ha) hu lim hb,
    fun h => ⟨a,_,lim h,rfl⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
