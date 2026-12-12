module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.GeodesicCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.ReferenceField
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ScalarPrimitive
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts


public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open FieldRecovery

open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups unitInterval

variable {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r} {D : Type}
  {X : Type u} [MetricSpace X] [Space X] [WSpace X]
  {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
  (m : CuspCorrectionData s gate P H A A' B) (d : D)

private lemma quarter_leg {a b : ℝ} (h : a ≤ b) : Leg (fun t ↦ (π/2) * t) a b (π/2) :=
  ⟨h, by positivity, fun _ _ _ _ ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < π/2)]⟩

private def ramp : ControlledGateLaws s (H+1) 0 1 Unit ℝ where
  high := by linarith [m.high]
  a0 := le_rfl
  ab := zero_le_one
  root _ := 0
  path _ _ t := (π/2) * t
  zero _ _ := mul_zero _
  v _ _ := π/2
  u _ _ := π/2
  first _ _ := quarter_leg le_rfl
  last _ _ := quarter_leg zero_le_one
  bound := ⟨⟨π/2,by positivity⟩, fun _ _ ↦ ⟨le_rfl,le_rfl⟩⟩

private def angle := (ramp m).field ()

private lemma outer (x : r.cap.X) (h : x ∉ ridge r (H+2)) : angle m x = π/2 := by
  obtain ⟨i,z,hz,rfl⟩ := on_hood s (show 1 ≤ H+1+1 by linarith [m.high])
    (by rwa [show H+1+1 = H+2 by ring])
  rw [angle, ControlledGateLaws.late _ _ _ hz]
  exact mul_one _

private def pan := swivel (angle m)

private lemma one (x : r.cap.X) (h : x ∉ ridge r (H+2)) : pan m x = 1 := by
  ext
  simp [pan, swivel_angle, outer m x h]

private def slid := FieldRecovery.meet (fun _ ↦ m.O d) (pilot m d) (pan m)

variable [Triad]

private lemma angle_lip : Lip (angle m) := (ramp m).even.lip ()

private lemma pan_lip : Lip (pan m) := tilt_lip (angle_lip m) (swivel_angle _)

private lemma slid_lip : Lip (slid m d) :=
  meet_lip (.frozen _) ((pilot_even m).lip d) (pan_lip m)

private lemma zero (x : r.cap.X) (h : x ∈ ridge r (H+1)) : pan m x = 0 := by
  ext
  have e : angle m x = 0 := (ramp m).core () h
  simp [pan, swivel_angle, e]

private lemma revision [DiskSpace X] :
    Revision (pilot m d) (FieldRecovery.meet (pilot m d) (fun _ ↦ m.O d) (pan m)) := by
  refine ⟨(ridge r H)ᶜ, (interior (ridge r (H+1)))ᶜ,
    (ridge_closed s m.high).isOpen_compl, isOpen_interior.isClosed_compl.isCompact,
    compl_subset_compl.mpr (fun x hx ↦ mem_interior_iff_mem_nhds.mpr
      (ridge_nhds s m.high (by linarith) hx)), pilot_liquid m d, ?_⟩
  rw [compl_compl]
  intro x hx
  rw [FieldRecovery.meet, zero m x (interior_subset hx), chord_zero]

section

variable [MeasurableSpace r.cap.X] [BorelSpace r.cap.X] [MeshCosts.Wash.{0}]

private lemma margin :
    (∫ x, dist (pilot m d x) (m.O d) ^ 2 * 2 ∂power (angle m)) ≤
      (A' + 2 * A)^2 * π^2 * ∑ i, (s.w i : ℝ) := by
  rw [← blank_bill]
  let μ := blank.bill id (angle m)
  have b := MeshCosts.Wash.bills blank_local
  have ae : ∀ᵐ x ∂μ, angle m x ≠ π/2 :=
    ae_iff.mpr (by simpa using level_null (angle_lip m) b (π/2))
  have mass : μ univ = ENNReal.ofReal (π^2/8 * ∑ i, (s.w i : ℝ)) := by
    refine ((ramp m).billed () blank_local b).trans (congrArg ENNReal.ofReal ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ControlledGateLaws.price, ramp]
    ring
  let : IsFiniteMeasure μ := ⟨mass.trans_lt ENNReal.ofReal_lt_top⟩
  calc
    _ ≤ ∫ _x, (A' + 2*A)^2 * 2 ∂μ := by
      refine integral_mono_of_nonneg
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (by norm_num)) (integrable_const _) ?_
      filter_upwards [ae] with x hx
      gcongr
      exact pilot_error m d (by_contra fun n ↦ hx (outer m x n))
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul, Measure.real, mass, ENNReal.toReal_ofReal (by positivity)]
      have : 0 ≤ (A'+2*A)^2 * π^2 * ∑ i, (s.w i : ℝ) := by positivity
      linarith

end

private lemma slid_cost [Nonempty X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
    [MeshCosts.Wash.{0}] [PairedData.{u}] :
    cost (slid m d) ≤ ENNReal.ofReal ((A' + 2*A)^2 * π^2 * ∑ i, (s.w i : ℝ)) := by
  borelize r.cap.X
  have f := (pilot_even m).lip d
  have g : Lip fun _ : r.cap.X ↦ m.O d := .frozen _
  have z : due (fun _ : r.cap.X ↦ m.O d) = 0 := by
    let := TopologicalSpace.metrizableSpaceMetric r.cap.X
    rw [due, cost_const, ENNReal.toReal_zero]
  have min := PairedData.closed.minimal f (meet_lip f g (pan_lip m)) (revision m d)
  have pos := measureReal_nonneg.trans min
  have cut := (PairedData.closed.cut f g (angle_lip m)
    (t := pan m) (swivel_angle _)).trans (margin m d)
  rw [← ENNReal.ofReal_toReal (PairedData.closed.finite (slid_lip m d))]
  apply ENNReal.ofReal_le_ofReal
  change due (FieldRecovery.meet (fun _ ↦ m.O d) (pilot m d) (pan m)) ≤ _
  linarith

private def triple : ControlledGateLaws s H 0 3 D X := clip m le_rfl (by norm_num)

private def backing := FieldRecovery.meet (fun x ↦ (hinge m x).symm (m.O d))
  ((triple m).field d) (pan m)

omit [Triad] in
private lemma backing_tail (x : r.cap.X) (h : x ∉ ridge r (H+2)) :
    backing m d x = (triple m).field d x := by
  rw [backing, FieldRecovery.meet, one m x h, chord_one]

private lemma backing_hold : Hold (backing m d) := by
  have f := (triple m).even.lip d
  intro t z hz
  by_cases h : t z ∈ ridge r (H+2)
  · obtain ⟨τ,-,eq⟩ := h
    obtain ⟨c,hc,e⟩ := wind_tile r (high_coe τ)
    obtain ⟨U,hU,L,hl⟩ := m.back_lip _ τ.im_pos
    let p := fun x ↦ (hinge m x).symm (m.O d)
    have hp : LocallyLipschitzOn (c.source ∩ U) (p ∘ c) := by
      intro w _
      refine ⟨L, _, self_mem_nhdsWithin, on_congr ((hl d).mono inter_subset_right) ?_⟩
      intro u hu
      change (hinge m (c u)).symm _ = _
      rw [e hu.1, hinge_wind]
    have loc : LocallyLipschitzOn (c.source ∩ U) (backing m d ∘ c) :=
      meet_local hp ((f c).mono inter_subset_left) ((pan_lip m c).mono inter_subset_left)
    obtain ⟨K,V,hV,hk⟩ := loc ⟨hc,mem_of_mem_nhds hU⟩
    rw [nhdsWithin_eq_nhds.mpr (inter_mem (c.open_source.mem_nhds hc) hU)] at hV
    have eq' := (e hc).trans ((wind_coe τ).trans eq)
    obtain ⟨C,hC⟩ := hold_of_tile c (t.hol hz) (eq' ▸ c.map_source hc)
      (by rwa [← eq', c.left_inv hc]) hk.holderOnWith
    exact ⟨C,1,one_pos,hC⟩
  · obtain ⟨K,U,hU,hk⟩ := f.exists_local t hz
    have op := (ridge_closed s (show 1 ≤ H+2 by linarith [m.high])).isOpen_compl
    refine ⟨K,1,one_pos,_,inter_mem hU (t.continuousAt hz (op.mem_nhds h)),
      (on_congr (hk.mono inter_subset_left) ?_).holderOnWith⟩
    exact fun _ hu ↦ backing_tail m d _ hu.2

private lemma triple_socket : Socket m d (H+3) ((triple m).field d) (pilot m d) :=
  clip_socket m d _ _ (by linarith [m.length_pos])

private lemma slid_socket : Socket m d (H+3) (backing m d) (slid m d) where
  in_hold := backing_hold m d
  out_hold := (slid_lip m d).hold
  mem x := by
    have hm := (triple_socket m d).mem x
    by_cases hx : x ∈ ridge r (H+2)
    · rw [backing, FieldRecovery.meet]
      apply m.convex d _ _ _ hm
      obtain ⟨τ,hτ,rfl⟩ := ridge_mono r (show H+2 ≤ H+3 by linarith) hx
      rw [hinge_base]
      exact m.back_mem _ _ hτ
    rwa [backing_tail m d x hx]
  turns x hx := by
    rw [slid, backing, FieldRecovery.meet, FieldRecovery.meet, (hinge m x).isometry.map_chord,
      IsometryEquiv.apply_symm_apply, (triple_socket m d).turns x hx]

variable [Nonempty X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}] [MeshCosts.Wash.{0}] [Score.{u,u}] [PairedData.{u}]

theorem pilot_cost :
    cost (pilot m d) ≤ ENNReal.ofReal
      (((A'+2*A)^2 * π^2 + 4*A^2) * ∑ i, (s.w i : ℝ)) := by
  have sw := swap m d (a := H+2) (by linarith [m.high]) (by linarith)
    (slid_socket m d) (triple_socket m d)
    (fun _ hx ↦ backing_tail m d _ hx)
    (fun x hx ↦ by rw [slid, FieldRecovery.meet, one m x hx, chord_one])
  apply le_trans (le_self_add (b := cost (backing m d)))
  rw [sw, add_mul ((A'+2*A)^2 * π^2), ENNReal.ofReal_add (by positivity) (by positivity),
    ControlledGateLaws.costed]
  refine add_le_add (slid_cost m d) (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [triple, ControlledGateLaws.price, clip, mul_zero, zero_mul, zero_div, zero_add, sub_zero]
  have le := pow_le_pow_left₀ (m.speed_pos i d) (m.speed i d) 2
  have h : 3 * m.a i d ^ 2 / 2 ≤ 4 * A^2 := by linarith [sq_nonneg A]
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (s.w i))]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
