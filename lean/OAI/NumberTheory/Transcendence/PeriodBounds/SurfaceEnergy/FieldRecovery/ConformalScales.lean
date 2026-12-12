module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import Mathlib.Analysis.Complex.Schwarz

/-!
# On "conformal coordinates normalized at scale h" (*Arithmetic estimates* §C.7)

Just sandwiching their unit disk between reference balls of radii
comparable to h suffices; the power bounds of `Lens` hold uniformly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
variable {A h : ℝ}

/-- Unit disk containment at scale h. We take the unit disk in coordinates
`z/r` (`r` being a local choice); so normalization is unaffected by changes
of units. -/
structure Stencil (A h : ℝ) (t : Tile S) (r : ℝ) : Prop where
  scale : 0 < r
  source : closedBall 0 r ⊆ t.source
  inner : closedBall (t 0) (h / A) ⊆ t '' closedBall 0 r
  outer : t '' closedBall 0 r ⊆ closedBall (t 0) (A * h)

theorem Lens.stencil {t : Tile S} {r : ℝ} (l : Lens A h t r) : Stencil A h t r :=
  ⟨l.scale, l.source, by simpa using l.inner 1 zero_lt_one le_rfl,
    by simpa using l.outer 1 zero_lt_one le_rfl⟩

theorem centered_inclusion (t u : Tile S) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : closedBall 0 a ⊆ t.source)
    (hu : closedBall 0 b ⊆ u.source) (he : t 0 = u 0)
    (h : t '' closedBall 0 a ⊆ u '' closedBall 0 b)
    {s : ℝ} (hs : s ≤ 1) :
    t '' closedBall 0 (s * a) ⊆ u '' closedBall 0 (s * b) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using h
  let f := u.symm ∘ t
  have z : f 0 = 0 := (congrArg u.symm he).trans
    (u.left_inv (hu (mem_closedBall_self hb.le)))
  have maps (w : ℂ) (hw : w ∈ ball 0 a) :
      t w ∈ u.target ∧ f w ∈ closedBall (f 0) b := by
    obtain ⟨y, hy, e⟩ := h ⟨w, ball_subset_closedBall hw, rfl⟩
    rw [z]
    change _ ∧ u.symm (t w) ∈ _
    rw [← e, u.left_inv (hu hy)]
    exact ⟨u.map_source (hu hy), hy⟩
  have diff : DifferentiableOn ℂ f (ball 0 a) := fun w hw =>
    (t.analytic_change u (ht (ball_subset_closedBall hw))
      (maps w hw).1).differentiableAt.differentiableWithinAt
  rintro _ ⟨w, hw, rfl⟩
  have ha' : w ∈ ball 0 a := lt_of_le_of_lt hw (mul_lt_of_lt_one_left ha hs)
  have schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff
    (fun w hw => (maps w hw).2) ha'
  rw [z] at schwarz
  exact ⟨f w, schwarz.trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans (by field_simp; exact le_rfl)),
    u.right_inv (maps w ha').1⟩

/-- Uniform conversion to lenses. -/
theorem stencil_lens (ht : Tape S) (ha : 1 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ (t : Tile S) (r : ℝ), Stencil A h t r → Lens B h t r := by
  obtain ⟨K, hk, round⟩ := ht.round
  have ha' := zero_lt_one.trans_le ha
  have hk' := zero_lt_one.trans_le hk
  let D := A * K
  let B := D * K
  have ad : A ≤ D := le_mul_of_one_le_right ha'.le hk
  have d1 := ha.trans ad
  have hd := ha'.trans_le ad
  have ab : A ≤ B := ad.trans (le_mul_of_one_le_right hd.le hk)
  have kb : K ≤ B := le_mul_of_one_le_left hk'.le d1
  refine ⟨B, ab, ?_⟩
  have scale (c : ℝ) (hp : 0 < c) : Tendsto (fun h => h * c) (𝓝[>] 0) (𝓝[>] 0) := by
    have t : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.mul_const c,
      eventually_mem_nhdsWithin.mono (fun _ h => mul_pos h hp)⟩
  filter_upwards [self_mem_nhdsWithin, (scale D hd).eventually round,
    (scale D⁻¹ (by positivity)).eventually round] with h hp big small t r g
  change 0 < h at hp
  refine ⟨ha.trans ab, hp, g.scale, g.source, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · obtain ⟨u, a, e, l⟩ := small (t 0)
    have sub := l.stencil.outer
    rw [e, show K * (h * D⁻¹) = h / A by unfold D; field_simp] at sub
    refine Subset.trans ?_ (centered_inclusion u t l.scale g.scale l.source g.source
      e (sub.trans g.inner) hs')
    rw [← e]
    refine (closedBall_subset_closedBall ?_).trans (l.inner s hs hs')
    rw [show s ^ B * h / B = s ^ B * (h * D⁻¹) / K by
      unfold B; rw [div_mul_eq_div_div]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hs hs' kb) (by positivity)) hk'.le
  · obtain ⟨u, a, e, l⟩ := big (t 0)
    have sub := l.stencil.inner
    rw [e, show h * D / K = A * h by unfold D; field_simp] at sub
    refine (centered_inclusion t u g.scale l.scale g.source l.source
      e.symm (g.outer.trans sub) hs').trans ((l.outer s hs hs').trans ?_)
    rw [e, show K * (h * D) = B * h by unfold B; ring]
    exact closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs' (one_div_le_one_div_of_le hk' kb))
      (mul_nonneg (hk'.le.trans kb) hp.le))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
