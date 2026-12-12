module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.BoundTransfer

/-!
# Tracking on meshes

Using uniform `Round` geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

class Geometry : Prop where
  room : ∀ (n : ℕ) {K : ℝ}, 1 ≤ K →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {ι : Type} [Finite ι]
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K →
      dist = tread p 1 → FieldRecovery.Round S A h

universe u

private theorem net
    {ι : Type} {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
    {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p)
    {r : ι → ℂ → ℂ} {P : ι → Port S} {w : ℝ}
    (hw : 0 ≤ w) (m : dist = tread p 1)
    (hs : ∀ i, Sits w (r i) (p i) (P i))
    {δ : ℝ} (hd : δ < 1) (hδ : ∀ i, InnerRadiusBound δ (r i))
    (x) : ∃ (i : ι) (γ : ℝ → S), γ 0 = x ∧ LipschitzOnWith 2 γ (Icc 0 1) ∧
        closedBall (γ 1) δ ⊆ (P i).disk := by
  obtain ⟨i,z,hz,rfl⟩ := hp.surj x
  refine ⟨i,p i ∘ AffineMap.lineMap z (r i 0),by simp,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s hs' t ht => ?_
    simpa only [Function.comp_apply, m, NNReal.coe_ofNat] using
      (tread_step p 1 i (convex_patch.mapsTo_lineMap hz (hs i).zero hs')
        (convex_patch.mapsTo_lineMap hz (hs i).zero ht)).trans (show _ ≤ 2 * dist s t by
          rw [dist_lineMap_lineMap, mul_comm]
          exact mul_le_mul_of_nonneg_right (dist_le_two hz (hs i).zero) dist_nonneg)
  · simp only [Function.comp_apply, AffineMap.lineMap_apply_one, ← (hs i).center]
    intro x hx
    exact (hs i).pudgy_tread hp hw (hδ i) zero_lt_one hd (m ▸ mem_closedBall'.mp hx)

theorem tracks [Geometry] [FieldRecovery.Tracking.{u}] (n : ℕ) {K ρ : ℝ}
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ D > (0:ℝ), ∀ {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {r : ι → ℂ → ℂ} {P : ι → Port S} {w : ℝ},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K →
      0 ≤ w → (∀ i, Sits w (r i) (p i) (P i)) →
      (∀ i, RadiusCriterion ρ (r i)) →
      Here.{u} M p r P D := by
  obtain ⟨A,hA,g⟩ := Geometry.room n hK
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), A*h < min ρ 1 :=
    (continuous_const.mul continuous_id').continuousWithinAt
      (gt_mem_nhds (by simpa using lt_min hρ one_pos))
  obtain ⟨h,room,hh',hh⟩ := (g.and (small.and self_mem_nhdsWithin)).exists
  let b := Real.log 32
  have pb : 0 < b := Real.log_pos (by norm_num)
  have eb : 16 < Real.exp b := by unfold b; rw [Real.exp_log (by norm_num)]; norm_num
  have ap := one_pos.trans_le hA
  have ph : 0 < h := hh
  obtain ⟨δ,hd,hd'⟩ := exists_between
    (show 0 < min (Real.exp (-b) ^ A * h / A) 1 from lt_min (by positivity) one_pos)
  obtain ⟨C,hC,track⟩ := FieldRecovery.Tracking.tracks.{u} A h δ hA hh hd
  refine ⟨7 * (C*2 + 2) + C*2,by positivity,?_⟩
  intro ι _ S _ _ _ M g p r P w hp' val H hw sits size
  have hp := hp'.toPresents
  let := hp.metric one_pos
  have m : dist = tread p 1 := rfl
  have := hp.compact
  have round := room hp' val H m
  apply mend hp m hw sits hh' round (fun i => (sits i).size hw hρ (size i)) pb eb hd hd'
    (show 0 < C*2 by positivity)
  -- InnerRadiusBound case, via FieldRecovery tracking
  intro Q s hs pd
  have leg := (legal_puff hp hs).puff_base pb.le
  have hnet := net hp pb.le m hs (lt_min_iff.mp hd').2 pd
  intro X _ _ _ _ _ _ _ f L hf fit u hu i z hz
  obtain ⟨F,e⟩ := hp.desc fit
  have lip : FaceLip L (fun j => F ∘ p j) := hf.congr fun j => (e j).symm
  rw [← show F (p i z) = _ from e i hz, mul_assoc]
  refine track leg round hnet (by positivity) F
    (lip.locallyLipschitz one_pos m).continuous ?_ ?_ hu _
  · intro x y hxy
    have h1 : tread p 1 x y < 1 := hxy.trans_lt (lt_min_iff.mp hh').2
    refine (lip.dist_le_tread h1).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (h1.le.trans (by norm_num)) L.coe_nonneg
  · intro j x hx
    rw [(hs j).disk pb.le] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    have hv' := interior_subset ((hs j).inner_subset pb.le hv)
    rw [show F (p j v) = _ from e j hv', mul_comm]
    exact ((hf j).dist_le_mul _ hv' _ (hs j).zero).trans
      (mul_le_mul_of_nonneg_left (dist_le_two hv' (hs j).zero) L.coe_nonneg)

theorem Tracking.of_prerequisites [Geometry] [FieldRecovery.Tracking.{u}] : Tracking.{u} where
  bound n := by
    intro K w ρ hK hw hρ
    obtain ⟨D,hD,t⟩ := tracks.{u} n hK hρ
    exact ⟨D,hD,fun hp hn hk => t hp hn hk hw.le⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
