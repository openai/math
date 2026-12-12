module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement

/-!
# Core net
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

variable {ι S : Type} [MetricSpace S] {M : Mesh ι} {p : ι → ℂ → S} {h A : ℝ}

def Pace (p : ι → ℂ → S) (h : ℝ) :=
  0 < h ∧ ∃ r : ℝ, 1 ≤ r ∧ ∀ x y, dist x y = h * tread p r x y

theorem Pace.unit (hp : dist = tread p 1) : Pace p 1 :=
  ⟨zero_lt_one,1,le_rfl,fun x y => by rw [one_mul,hp]⟩

theorem Pace.dist_le (m : Pace p h) (i : ι) {z w : ℂ} (hz : z ∈ patch) (hw : w ∈ patch) :
    dist (p i z) (p i w) ≤ h * dist z w := by
  obtain ⟨hh,r,_,d⟩ := m
  rw [d]
  exact mul_le_mul_of_nonneg_left (tread_step _ _ _ hz hw) hh.le

theorem Pace.cov (m : Pace p h) (hp : M.Presents p) (hA : 8 ≤ A) (x) :
    ∃ i, dist x (p i core) ≤ A * h := by
  obtain ⟨i,z,hz,rfl⟩ := hp.surj x
  refine ⟨i,(m.dist_le i hz core_mem).trans ?_⟩
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left ((dist_le_two hz core_mem).trans (by linarith)) m.1.le

theorem Pace.corner (m : Pace p h) (hp : M.Presents p) (i)
    {s : ℝ} (hs : s ≤ 1/8) :
    closedBall (p i core) (h*s) ⊆ p i '' (closedBall core s ∩ interior patch) := by
  obtain ⟨hh,r,hr,d⟩ := m
  intro x hx
  rw [mem_closedBall',d,mul_le_mul_iff_right₀ hh] at hx
  have safe := (closedBall_subset_closedBall hs).trans closedBall_core
  obtain ⟨z,hz,rfl⟩ := hp.lift_closedBall (by linarith) safe (by linarith) hx
  exact ⟨z,⟨hz,safe hz⟩,rfl⟩

theorem Pace.sep (m : Pace p h) (hp : M.Presents p) (hA : 8 ≤ A) :
    Pairwise fun i j => h / A ≤ dist (p i core) (p j core) := by
  intro i j hn
  by_contra! hc
  rw [div_eq_mul_one_div] at hc
  obtain ⟨z,⟨_,hz⟩,ez⟩ := m.corner hp j
    (one_div_le_one_div_of_le (by norm_num) hA) (mem_closedBall.mpr hc.le)
  exact hn (hp.eq_of_mem_interior hz core_mem ez).1.symm

theorem Pace.stipple [ChartedSpace ℂ S]
    (m : Pace p h) (hp : M.Presents p)
    {c : ℝ} (hA : 8 ≤ A) (hc : c ∈ Ioc (0:ℝ) 1)
    {r : ι → ℂ → ℂ} {P : ι → Port S}
    (hs : ∀ i, Sits (Real.log 16) (r i) (p i) (P i))
    (ht : ∀ i, Tiny A c (r i)) :
    FieldRecovery.BufferedNet A h c P := by
  have hw : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have center (i) : (P i).center = p i core := by rw [(hs i).center, (ht i).heart]
  refine ⟨⟨by linarith, m.1, hc, ?_, ?_, legal_puff hp hs⟩,fun i => ?_,fun i => ?_⟩
  · simpa only [center] using m.sep hp hA
  · simpa only [center] using m.cov hp hA
  · obtain ⟨hh,a,ha,d⟩ := m
    intro x hx
    rw [mem_closedBall',d, mul_comm _ h,mul_div_assoc,mul_le_mul_iff_right₀ hh] at hx
    refine (hs i).pudgy_tread hp hw (ht i).inner (by linarith) ?_ hx
    have upper := Real.rpow_le_one hc.1.le hc.2 (show 0 ≤ A by linarith)
    exact (div_lt_one (by linarith : 0 < A) |>.mpr (by linarith)).trans_le ha
  · rw [center, (hs i).collar]
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall, mul_comm A, mul_assoc]
    exact (m.dist_le i (interior_subset ((hs i).patch_subset hz)) core_mem).trans
      (mul_le_mul_of_nonneg_left ((ht i).outer hz) m.1.le)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
