module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Radii
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DerivativeScales
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.TriangleTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScalarEvaluation

/-!
# Inner radius

FieldRecovery (in particular Kernel), MetricMesh (in particular DigitBand) and WeakCalculus
do all the heavy lifting here. Uses their conventions and math;
cf. FieldRecovery.Lens.weaken for the final geometry comparison, FieldRecovery.Crawl
for related calculations (fixed surface), including tiny code
adaptation on derivative of identity.

Also links the outstanding scalar law via ScalarFillingEnergy.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

public theorem RealFillingValue.of_prerequisites [ScalarFillingEnergy] : RealFillingValue where
  value := ScalarFillingEnergy.total

public theorem Iris.of_prerequisites [DigitBand.{0}] [FieldRecovery.Kernel] : Iris where
  inner n {K B δ d η} hK hB hδ hd hη := by
    obtain ⟨A, ha, room⟩ := DigitBand.round n hK hB
    have bp := one_pos.trans_le hB
    have ap := one_pos.trans_le ha
    let k := min η 1
    have kp : 0 < k := lt_min hη one_pos
    obtain ⟨ε, ⟨εp, εsmall⟩, kernel⟩ :=
      FieldRecovery.Kernel.interior k⁻¹ ((one_le_inv₀ kp).mpr (min_le_right ..))

    -- Choose a lens scale, staying in the comparison chart
    -- and staying in the open face.
    let z := min δ (1/2)
    have zp : 0 < z := lt_min hδ (by norm_num)
    obtain ⟨h, rd, c⟩ := (room.and
      (Ioc_mem_nhdsGT (by positivity : 0 < min d (z/B) / A))).exists
    obtain ⟨dLim, zLim⟩ := le_min_iff.mp ((le_div_iff₀' ap).mp c.2)
    have := c.1
    let r₀ := ε ^ A * h / A
    refine ⟨r₀ / B, by unfold r₀; positivity, ?_⟩

    intro S _ _ _ ι _ M p g w r i P t b hp hn hg gauge hw hs margin eq pos src cover lower
    have sound : P.sound := by simpa using (hs.restrict hw).sound
    obtain ⟨u,s,us,l⟩ := rd hp hn hg gauge P.center
    obtain ⟨v,vp⟩ := WeakCalculus.face_tile hp i

    -- Lens disk lies in the chart.
    have near := l.stencil.outer
    rw [us] at near
    rw [eq] at cover
    have chart := near.trans ((closedBall_subset_closedBall dLim).trans cover)

    -- Both lens disk and hole lie in the planar region (face).
    have planar : P.disk ∪ (u '' closedBall 0 s) ⊆ v.target := by
      rw [vp, hs.disk hw]
      refine union_subset (image_mono (hs.inner_subset hw)) ?_
      intro x hx
      have core := (closedBall_subset_closedBall (show z ≤ δ from min_le_left ..)).trans margin
      obtain ⟨y, hy, hyx⟩ := hp.lift_closedBall one_pos core
        (lt_of_le_of_lt (min_le_right ..) (by norm_num)) (i := i) (x := x) (by
          rw [← hs.center]
          exact (gauge.lower ..).trans ((le_div_iff₀' bp).mp
            ((mem_closedBall'.mp (near hx)).trans zLim)))
      exact ⟨y, core hy, hyx⟩

    have rel : b ≤ k⁻¹ * ‖deriv (t.symm ∘ P.tile) 0‖ * P.radius := by
      rw [mul_assoc, le_inv_mul_iff₀ kp]
      refine le_trans (mul_le_mul_of_nonneg_right (min_le_left η 1) pos.le) ?_
      rcases lower with ⟨rfl, lo⟩ | lo
      · have twin : P.tile.symm ∘ P.tile =ᶠ[𝓝 (0:ℂ)] id :=
          (P.tile.open_source.eventually_mem (src (mem_closedBall_self pos.le))).mono
            fun _ h => P.tile.left_inv h
        simpa [twin.deriv_eq] using lo
      exact lo

    have key := kernel P sound t b pos src eq rel u s l.scale l.source us chart v planar
    -- Read off the radius in face coordinates.
    refine hs.pudgy_of_inner hp.toPresents hw (by unfold r₀; positivity) (fun y hy hy' => ?_)
    apply key
    refine l.inner ε εp εsmall ?_
    rw [us, hs.center]
    exact (gauge.upper ..).trans ((le_div_iff₀' bp).mp
      ((tread_step _ _ _ hy' hs.zero).trans hy))

  lenses {S} e m _ h {B} hb h₁ h₂ {A a b} {t} l := by
    have ap := one_pos.trans_le l.one_le
    have bp := one_pos.trans_le hb
    have hp := l.pos
    have ab : A ≤ A * B := le_mul_of_one_le_right ap.le hb
    refine @FieldRecovery.Lens.mk _ (e.replaceTopology h) _ _ _ _ _ (l.one_le.trans ab) hp l.scale l.source
      (fun s hs s₁ x hx => ?_) (fun s hs s₁ x hx => ?_)
    · refine l.inner s hs s₁ ((h₁ ..).trans ?_)
      rw [← le_div_iff₀' bp, ← div_mul_eq_div_div]
      exact (show e.dist x _ ≤ _ from hx).trans (by
        gcongr ?_ * _ / _; exact FieldRecovery.rpow_down hs.le s₁ ap.le ab)
    · refine (h₂ ..).trans ((mul_le_mul_of_nonneg_left (l.outer s hs s₁ hx) bp.le).trans ?_)
      rw [← mul_assoc, ← mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_left
        (FieldRecovery.rpow_down hs.le s₁ (by positivity) (one_div_le_one_div_of_le ap ab)) (by positivity)
  shrink hs h := hs.restrict h
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
