module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.ReferenceCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspReference
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus


public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open FieldRecovery
section
open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups unitInterval

variable {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r} {D : Type}
  {X : Type u} [MetricSpace X] [Space X] [WSpace X]
  {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
  (m : CuspCorrectionData s gate P H A A' B) (d : D)

private def splice (i : s.I) (t : ℝ) : X :=
  if ht : t ∈ Icc 0 m.L then
    chord (P d) (m.ray i d m.L) ⟨t/m.L,
      div_nonneg ht.1 m.length_pos.le, (div_le_one m.length_pos).mpr ht.2⟩
  else m.ray i d t

private lemma late (i) (t : ℝ) (le : m.L ≤ t) : splice m d i t = m.ray i d t := by
  rw [splice]
  split
  · rename_i ht
    cases le.antisymm ht.2
    simp [m.length_pos.ne']
  · rfl

private def rapid (i) := dist (P d) (m.ray i d m.L) / m.L

private lemma time (i) : rapid m d i ^ 2 ≤ m.a i d ^ 2 + 2 * B / m.L := by
  have e := m.extra i d
  rw [ray_dist m d i m.length_pos.le] at e
  have := m.length_pos
  unfold rapid
  field_simp
  linarith

private def bend : ControlledGateLaws s H m.L (m.L+1) D X where
  high := m.high
  a0 := m.length_pos.le
  ab := by linarith
  root := P
  path i d := splice m d i
  v i d := rapid m d i
  u := m.a
  zero i d := by simp [splice, m.length_pos.le]
  first i d := by
    have := m.length_pos
    refine ⟨this.le, by unfold rapid; positivity, fun x hx y hy ↦ ?_⟩
    rw [splice, splice, dite_eq_left hx, dite_eq_left hy, dist_chord_time, Subtype.dist_eq,
      Real.dist_eq]
    simp only [← sub_div, abs_div, abs_of_pos this, rapid]
    ring
  last i d :=
    ⟨by linarith, m.speed_pos i d, fun x hx y hy ↦ by
      rw [late _ _ _ _ hx.1, late _ _ _ _ hy.1,
          m.dist_ray _ _ _ (m.length_pos.le.trans hx.1) _ (m.length_pos.le.trans hy.1)]⟩
  bound := by
    let K := A^2 + 2*B/m.L
    refine ⟨⟨Real.sqrt K,Real.sqrt_nonneg K⟩, fun i d ↦ ?_⟩
    have v := pow_le_pow_left₀ (m.speed_pos i d) (m.speed i d) 2
    have := m.length_pos
    have := m.extra_const
    exact ⟨Real.le_sqrt_of_sq_le ((time m d i).trans (by unfold K; gcongr)),
      Real.le_sqrt_of_sq_le (v.trans (le_add_of_nonneg_right (by positivity)))⟩

private def straight : ControlledGateLaws s H m.L (m.L+1) D X :=
  clip m m.length_pos.le (by linarith)

private lemma save (i) :
    (bend m).price d i ≤ (straight m).price d i + B * s.w i := by
  have := m.length_pos
  have h : ((s.w i : ℝ) * m.L * (m.a i d ^ 2 + 2*B/m.L))/2 =
      ((s.w i : ℝ) * m.L * m.a i d ^ 2)/2 + B * s.w i := by
    field_simp
  have t := mul_le_mul_of_nonneg_left (time m d i)
    (show 0 ≤ (s.w i : ℝ) * m.L by positivity)
  simp only [ControlledGateLaws.price, straight, bend, clip]
  linarith

open scoped Classical in
private def finalField (x : r.cap.X) : X :=
  if x ∈ ridge r (H+(m.L+1)) then hinge m x ((bend m).field d x) else pilot m d x

private lemma start (x) (hx : x ∈ ridge r (H+(m.L+1))) :
    finalField m d x = hinge m x ((bend m).field d x) :=
  ite_eq_left hx

private lemma in_edge :
    EqOn ((straight m).field d) ((bend m).field d) (ridge r (H+m.L))ᶜ := by
  intro x hx
  have hm : H ≤ H+m.L := le_add_of_nonneg_right m.length_pos.le
  obtain ⟨i,z,hz,rfl⟩ := on_hood s (m.high.trans hm) hx
  rw [ControlledGateLaws.reach _ _ _ (disc_mono s i hm hz), ControlledGateLaws.reach _ _ _ (disc_mono s i hm hz)]
  refine (late m d i _ ?_).symm
  unfold tick
  split
  · linarith
  rename_i hn
  exact le_min (by linarith [(altitude_iff s i hn).mp hz]) (by linarith)

variable [Triad]

private lemma straight_socket :
    Socket m d (H+(m.L+1)) ((straight m).field d) (pilot m d) :=
  clip_socket m d _ _ (by linarith)

private lemma out_edge : EqOn (pilot m d) (finalField m d) (ridge r (H+m.L))ᶜ := by
  intro x hx
  rw [finalField]
  split
  · rename_i h
    rw [← in_edge m d hx, (straight_socket m d).turns _ h]
  · rfl

private lemma stays (x) : (bend m).field d x ∈ m.K d := by
  refine (bend m).every d _ (m.P_mem d) ?_ x
  intro i t ht
  change splice m d i t ∈ _
  rw [splice]
  split
  · exact m.convex d _ (m.P_mem d)
      _ (m.ray_mem _ _ _ ⟨m.length_pos.le,by linarith⟩) _
  · exact m.ray_mem _ _ _ ⟨ht.1, ht.2.trans (by linarith)⟩

private lemma even : EvenHold (finalField m) :=
  gate_glue m (a := H+m.L) (by linarith [m.length_pos,m.high]) (by linarith)
    (bend m).even (fun d ↦ stays m d) (pilot_even m)
    (fun x hx d ↦ start m d x hx) (fun _ hx d ↦ (out_edge m d hx).symm)

private lemma bend_socket :
    Socket m d (H+(m.L+1)) ((bend m).field d) (finalField m d) :=
  ⟨((bend m).even.lip d).hold, (even m).hold d, stays m d,
    fun _ hx ↦ (start m d _ hx).symm⟩

private lemma final_core (τ) (h : inCore H τ) :
    finalField m d (base r τ) = gate τ (P d) := by
  have hb : base r τ ∈ ridge r H := ⟨τ,h,rfl⟩
  rw [start m d _ (ridge_mono r (by linarith [m.length_pos]) hb),
    ControlledGateLaws.core _ _ hb, hinge_base]
  rfl

variable [Nonempty X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}] [MeshCosts.Wash.{0}] [Score.{u,u}] [PairedData.{u}]

private lemma final_cost :
    cost (finalField m d) ≤ ENNReal.ofReal
      (((A'+2*A)^2 * π^2 + 4*A^2 + B) * ∑ i, (s.w i : ℝ)) := by
  have sw := swap m d (by linarith [m.high,m.length_pos]) (by linarith)
    (straight_socket m d) (bend_socket m d) (in_edge m d) (out_edge m d)
  rw [ControlledGateLaws.costed, ControlledGateLaws.costed] at sw
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  apply le_trans (le_of_eq sw)
  rw [add_mul, ENNReal.ofReal_add (by positivity)
    (mul_nonneg m.extra_const (by positivity)), add_assoc, add_comm (ENNReal.ofReal (B * _))]
  refine add_le_add (pilot_cost m d)
    ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ save m d i

end

variable [Triad] [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}] [MeshCosts.Wash.{0}] [Score.{u,u}] [PairedData.{u}]

theorem _root_.OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspReferenceCosts.of_prerequisites :
    CuspReferenceCosts.{u} where
  reference m d := ⟨pilot m d, (pilot_even m).lip d,
    fun τ h ↦ (pilot_core m d ⟨τ,h,rfl⟩).trans (by rw [hinge_base]),
    pilot_hood m d, pilot_wholo m d, pilot_cost m d⟩

theorem _root_.OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Weld.of_prerequisites :
    Weld.{u} where
  weld := by
    intro X _ _ _ _ _ _ _ D R r s gate P H A A' B m
    have := r.cap.conn
    exact ⟨finalField m, (even m).hold, even m, (even m).bounded,
      fun d ↦ final_core m d, fun d ↦ final_cost m d⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
