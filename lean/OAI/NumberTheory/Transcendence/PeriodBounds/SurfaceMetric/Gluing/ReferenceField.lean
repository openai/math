module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.GeodesicFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.NestedCores
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups unitInterval

variable {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r} {D : Type}
  {X : Type u} [MetricSpace X] [Space X] [WSpace X]
  {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
  (m : CuspCorrectionData s gate P H A A' B) (d : D)

variable {M : ℝ}

def pilot : r.cap.X → X :=
  join s H (fun x ↦ hinge m x (m.Q d)) (fun i ↦ m.tail i d)

lemma pilot_hood (i : s.I) :
    EqOn (pilot m d ∘ s.c i) (m.tail i d) (disc s i H) :=
  fun _ hz ↦ join_hood s m.high i hz (fun x ↦ hinge m x (m.Q d)) (fun i ↦ m.tail i d)

lemma pilot_wholo (i : s.I) : WHolo (pilot m d ∘ s.c i) (disc s i H) := by
  have rad : cuspRadius (s.w i) H ≤ 1 := by
    have e : cuspRadius (s.w i) 0 = 1 := by simp [cuspRadius]
    rw [← e]
    exact (cuspRadius_strictAnti (s.pos i)).antitone (zero_le_one.trans m.high)
  exact ((m.tail_w i d).mono (ball_subset_ball rad)).congr (pilot_hood m d i).symm

lemma ray_leg (i : s.I) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    Leg (m.ray i d) a b (m.a i d) :=
  ⟨hb, m.speed_pos i d, fun _ hx _ hy ↦
    m.dist_ray i d _ (ha.trans hx.1) _ (ha.trans hy.1)⟩

lemma ray_dist (i : s.I) (h : 0 ≤ M) : dist (m.Q d) (m.ray i d M) = m.a i d * M := by
  rw [← m.zero i d, m.dist_ray i d 0 le_rfl M h, zero_sub, abs_neg, abs_of_nonneg h]

def clip {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ControlledGateLaws s H a b D X where
  high := m.high
  a0 := ha
  ab := hab
  root := m.Q
  path := m.ray
  v := m.a
  u := m.a
  zero := m.zero
  first i d := ray_leg m d i le_rfl ha
  last i d := ray_leg m d i ha hab
  bound := ⟨⟨A,m.speed_const⟩, fun i d ↦ ⟨m.speed i d,m.speed i d⟩⟩

variable [Triad]

lemma pilot_core {x} (hx : x ∈ ridge r H) :
    pilot m d x = hinge m x (m.Q d) :=
  join_core s m.high hx (fun x ↦ hinge m x (m.Q d)) (fun i ↦ m.tail i d)

lemma pilot_side (i : s.I) {τ : ℍ} (ht : H ≤ τ.im) :
    pilot m d (vane s i τ) = m.tail i d (qParam (s.w i) τ) := by
  rcases ht.eq_or_lt with e|lt
  · rw [pilot_core _ _ ((ridge_vane s i (m.high.trans ht)).mpr e.ge),
      m.tail_eq i d τ ht, ← e, sub_self, m.zero, vane_coe, hinge_base]
  · rw [← param s i (m.high.trans_lt lt)]
    exact pilot_hood m d i (q_disc s i lt)

lemma pilot_even : EvenLip (pilot m) := by
  refine Span.even (s := s) ⟨?_, ?_, ?_⟩ m.high
  · intro z hz
    obtain ⟨U,hU,K,hk⟩ := m.ref_lip z hz
    refine ⟨U,hU,K, fun d ↦ on_congr
      ((hk d).mono (inter_subset_left.trans inter_subset_left)) ?_⟩
    intro w hw
    rw [Function.comp_apply, pilot_core _ _ hw.2, hinge_wind]
  · intro i z hz
    let q := qParam (s.w i : ℝ)
    have yp := zero_lt_one.trans_le (m.high.trans hz)
    have hq : q z ∈ ball (0 : ℂ) 1 := by
      simpa [q] using (norm_qParam_lt_iff (Nat.cast_pos.mpr (s.pos i)) 0 z).mpr yp
    obtain ⟨U,hU,K,hk⟩ := m.tail_lip i _ hq
    have diff : Differentiable ℂ q := differentiable_qParam
    obtain ⟨L,T,hT,hl⟩ := (diff.analyticAt z).contDiffAt.exists_lipschitzOnWith
    refine ⟨_, inter_mem hT (diff.continuous.continuousAt hU), K * L, fun d ↦
      on_congr ((hk d).comp (hl.mono (inter_subset_left.trans inter_subset_left))
        (fun _ hx ↦ hx.1.2)) ?_⟩
    intro w hw
    exact pilot_side m d i (τ := ⟨w, zero_lt_one.trans_le (m.high.trans hw.2)⟩) hw.2
  · intro i
    obtain ⟨U,hU,K,hk⟩ := m.tail_lip i _ (mem_ball_self one_pos)
    exact ⟨U ∩ disc s i H, inter_mem hU (ball_mem_nhds _ (cuspRadius_pos ..)), K,
      fun d ↦ on_congr ((hk d).mono inter_subset_left) (fun _ hx ↦ pilot_hood m d i hx.2)⟩

lemma pilot_liquid [DiskSpace X] : WeakHarmonic (pilot m d) (ridge r H)ᶜ := by
  refine WeakHarmonic.of_locally ((pilot_even m).lip d).continuous.continuousOn (fun x hx ↦ ?_)
  obtain ⟨i,hi⟩ := on_hood s m.high (interior_subset hx)
  refine ⟨_, (hood_open s m.high i).mem_nhds hi,
    liquid_via_tile (s.c i) (hood_target s m.high i) ((pilot_wholo m d i).mono ?_)⟩
  rintro z ⟨hz,w,hw,e⟩
  exact ((s.c i).injOn (disc_source s m.high i hw) hz e) ▸ hw

private lemma collar (s : LevelThreeCuspData R r) (hh : 1 ≤ H)
    {x} (hx : x ∈ ridge r (H + M)) (h : x ∉ ridge r H) :
    ∃ (i : s.I) (τ : ℍ), x = vane s i τ ∧ H < τ.im ∧ τ.im - H ≤ M := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨i,τ,ht,e⟩ := (s.tails H z).mp (fun he ↦ h ⟨z,he,rfl⟩)
  have eq : base r z = vane s i τ :=
    (congrArg r.cap.ι e).trans (vane_coe ..).symm
  have le : τ.im ≤ H + M := (ridge_vane s i (hh.trans ht.le)).mp ⟨z,hz,eq⟩
  exact ⟨i,τ,eq,ht,by linarith⟩

lemma clip_socket {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ m.L + 3) :
    Socket m d (H+b) ((clip m ha hab).field d) (pilot m d) where
  in_hold := ((clip m ha hab).even.lip d).hold
  out_hold := ((pilot_even m).lip d).hold
  mem := (clip m ha hab).every d _ (m.Q_mem d) (fun i t ht ↦
    m.ray_mem i d t ⟨ht.1, ht.2.trans hb⟩)
  turns x hx := by
    by_cases h : x ∈ ridge r H
    · rw [pilot_core _ _ h, ControlledGateLaws.core _ _ h]
      rfl
    obtain ⟨i,τ,rfl,ht,hb⟩ := collar s m.high hx h
    rw [pilot_side _ _ i ht.le, m.tail_eq i d τ ht.le,
      ControlledGateLaws.side (z := τ) _ _ _ ht.le, min_eq_left (show (τ : ℂ).im - H ≤ b from hb),
      vane_coe, hinge_base]
    rfl

lemma pilot_error {x} (hx : x ∈ ridge r (H + 2)) :
    dist (pilot m d x) (m.O d) ≤ A' + 2 * A := by
  have core : dist (hinge m x (m.Q d)) (m.O d) ≤ A' := by
    obtain ⟨τ,hτ,rfl⟩ := hx
    rw [hinge_base]
    exact m.error d τ hτ
  rw [add_comm]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ core)
  by_cases h : x ∈ ridge r H
  · rw [pilot_core _ _ h, dist_self]
    exact mul_nonneg (by norm_num) m.speed_const
  obtain ⟨i,τ,rfl,ht,hb⟩ := collar s m.high hx h
  rw [pilot_side _ _ i ht.le, m.tail_eq i d τ ht.le,
    vane_coe, hinge_base, IsometryEquiv.dist_eq, dist_comm,
    ray_dist m d i (by linarith), mul_comm]
  exact mul_le_mul hb (m.speed i d) (m.speed_pos i d) (by norm_num)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
