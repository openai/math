module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Calls and W centers

A minimal compatibility condition `WOrder` gives mean convexity of calls
and tails under circle interpolation. Volumes interpolate by the arithmetic
mean even without the order condition, since they are opposite Busemann
potentials.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology
open CAT
open scoped NNReal

/-- Monotonicity of circle centers. -/
class WOrder (X : Type*) [MetricSpace X] [WSpace X] [Preorder X] : Prop where
  wCenter_mono {u v : C(Circle, X)} : (∀ z, u z ≤ v z) → wCenter u ≤ wCenter v

export WOrder (wCenter_mono)

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]

def shiftLine (x : X) : Line X where
  path := shift x
  speed := 1
  dist_eq s t := by rw [dist_shift_left, mul_one]

theorem shiftLine_speed (x : X) : (shiftLine x).speed = 1 := rfl

theorem shiftLine_apply (x : X) (s : ℝ) : shiftLine x s = shift x s := rfl

omit [Lattice X] [Book X] [Priced X] in
private theorem bus_eq (r : Ray X) (y : X) (a b : ℝ)
    (h : ∀ t : ℝ≥0, dist y (r t) ^ 2 = a + 2*t*b + (t*r.speed)^2) : r.bus y = b := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  have hl := ((tendsto_const_nhds (x := a/2)).div_atTop ht).add_const b
  rw [zero_add] at hl
  refine tendsto_nhds_unique (r.tendsto_sq y) (hl.congr' ?_)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t (ht : 0 < (t : ℝ))
  rw [h]
  field_simp
  ring

theorem shiftLine_pos (x y : X) : (shiftLine x).pos.bus y = vol x - vol y := by
  apply bus_eq _ _ (dist x y ^ 2)
  intro t
  rw [dist_comm, Line.pos_apply, shiftLine_apply, Line.pos_speed, shiftLine_speed, dist_shift_sq,
      mul_one]

theorem shiftLine_neg (x y : X) : (shiftLine x).neg.bus y = vol y - vol x := by
  apply bus_eq _ _ (dist x y ^ 2)
  intro t
  rw [dist_comm, Line.neg_apply, shiftLine_apply, Line.neg_speed, shiftLine_speed, dist_shift_sq]
  ring

theorem shiftLine_parallel (x y : X) : y ∈ (shiftLine x).parallel := by
  simp [Line.parallel, shiftLine_pos, shiftLine_neg]

theorem shiftLine_shift [Space X] [CompleteSpace X] (x y : X) (t : ℝ) :
    (shiftLine x).shift t y = shift y t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ?_ le_rfl
  rw [Line.dist_shift_sq _ (shiftLine_parallel ..) (shiftLine_parallel ..), dist_comm,
      dist_shift_self, shiftLine_pos, shiftLine_pos, vol_shift, shiftLine_speed, sq_abs]
  exact le_of_eq (by ring)

variable [WSpace X]

theorem vol_wCenter (u : C(Circle, X)) :
    vol (wCenter u) = ∫ z, vol (u z) ∂circleMeasure := by
  have h := (shiftLine (u 1)).bus_wCenter (u := u) (fun z => shiftLine_parallel ..)
  simp only [shiftLine_pos] at h
  rw [integral_sub (integrable_const _) (loop_integrable (by fun_prop)), integral_const,
      probReal_univ, one_smul] at h
  linarith

theorem wCenter_shift [CompleteSpace X] (u v : C(Circle, X)) {t : Circle → ℝ}
    (ht : Continuous t) (h : ∀ z, v z = shift (u z) (t z)) :
    wCenter v = shift (wCenter u) (∫ z, t z ∂circleMeasure) := by
  let : Space X := isCAT
  rw [← shiftLine_shift (u 1)]
  exact Line.shift_wCenter _ (fun z => shiftLine_parallel ..) ht
    (fun z => by rw [shiftLine_shift]; exact h z)

theorem wMap_shift [CompleteSpace X] (s : ℝ) : WMap (fun x : X => shift x s) where
  continuous := by fun_prop
  map u v h := by
    simpa using (wCenter_shift u v (t := fun _ => s) continuous_const (fun z => (h z).symm)).symm

variable [WOrder X]

theorem gap_wCenter_le (u v : C(Circle, X)) :
    gap (wCenter u) (wCenter v) ≤ ∫ z, gap (u z) (v z) ∂circleMeasure := by
  let : TopologicalLattice X := topologicalLattice
  let w : C(Circle, X) := ⟨_, u.continuous.sup v.continuous⟩
  have h : wCenter u ⊔ wCenter v ≤ wCenter w :=
    sup_le (wCenter_mono fun _ => le_sup_left) (wCenter_mono fun _ => le_sup_right)
  unfold gap
  refine (sub_le_sub_right (vol_mono h) _).trans ?_
  rw [vol_wCenter, vol_wCenter, ← integral_sub]
  · exact le_rfl
  · exact loop_integrable (by fun_prop)
  · exact loop_integrable (by fun_prop)

theorem tail_zero_wCenter_le (u v : C(Circle, X)) :
    tail (wCenter u) (wCenter v) 0 ≤ ∫ z, tail (u z) (v z) 0 ∂circleMeasure := by
  let : TopologicalLattice X := topologicalLattice
  let w : C(Circle, X) := ⟨_, u.continuous.sup v.continuous⟩
  have h : wCenter v ≤ wCenter w := wCenter_mono fun _ => le_sup_right
  refine (tail_mono_right _ h _).trans ((tail_le_dist ..).trans ?_)
  simp_rw [tail_zero_eq_dist_sup]
  exact dist_wCenter_le u w

variable [CompleteSpace X]

theorem call_wCenter_le_integral (u v : C(Circle, X)) {t : Circle → ℝ} (ht : Continuous t) :
    call (wCenter u) (wCenter v) (∫ z, t z ∂circleMeasure) ≤
    ∫ z, call (u z) (v z) (t z) ∂circleMeasure := by
  let w : C(Circle, X) := ⟨_, continuous_shift_comp u.continuous ht⟩
  rw [call, ← wCenter_shift u w ht (fun _ => rfl)]
  exact gap_wCenter_le v w

theorem tail_wCenter_le_integral (u v : C(Circle, X)) {t : Circle → ℝ} (ht : Continuous t) :
    tail (wCenter u) (wCenter v) (∫ z, t z ∂circleMeasure) ≤
    ∫ z, tail (u z) (v z) (t z) ∂circleMeasure := by
  let w : C(Circle, X) := ⟨_, continuous_shift_comp u.continuous ht⟩
  have hw (z) : w z = shift (u z) (t z) := rfl
  simpa only [wCenter_shift u w ht hw, hw, tail_shift_left, zero_add] using tail_zero_wCenter_le w v

theorem call_wCenter_le (u v : C(Circle, X)) (s : ℝ) :
    call (wCenter u) (wCenter v) s ≤ ∫ z, call (u z) (v z) s ∂circleMeasure := by
  simpa using call_wCenter_le_integral u v (t := fun _ => s) continuous_const

theorem tail_wCenter_le (u v : C(Circle, X)) (s : ℝ) :
    tail (wCenter u) (wCenter v) s ≤ ∫ z, tail (u z) (v z) s ∂circleMeasure := by
  simpa using tail_wCenter_le_integral u v (t := fun _ => s) continuous_const

theorem strip_wCenter {u v : C(Circle, X)} {s : ℝ} (h : ∀ z, Strip (u z) (v z) s) :
    Strip (wCenter u) (wCenter v) s := by
  have aux (u v : C(Circle, X)) (h : ∀ z, u z ≤ shift (v z) s) :
      wCenter u ≤ shift (wCenter v) s := by
    let w : C(Circle, X) := ⟨_, continuous_shift_comp v.continuous (continuous_const (y := s))⟩
    rw [(wMap_shift s).map v w (fun _ => rfl)]
    exact wCenter_mono h
  exact ⟨aux _ _ (fun z => (h z).1), aux _ _ (fun z => (h z).2)⟩

omit [WSpace X] [WOrder X] [CompleteSpace X]

variable {Y : Type*} [TopologicalSpace Y]

def cut (u : C(Y, X)) (x : X) (s : ℝ) : C(Y, X) :=
  ⟨fun z => clip (u z) x s, by fun_prop⟩

theorem strip_cut (u : C(Y, X)) (x : X) {s : ℝ} (hs : 0 ≤ s) (z : Y) :
    Strip (cut u x s z) x s := clip_strip _ _ hs

theorem tendsto_cut (u : C(Y, X)) (x : X) : Tendsto (cut u x) atTop (𝓝 u) := by
  refine ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun z => ?_))
  have h : Tendsto (fun p : ℝ × Y => u p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z)) :=
    (u.continuous.tendsto _).comp tendsto_snd
  refine (h.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  refine ((tendsto_clip (u z) x).comp tendsto_fst).congr_dist ?_
  rw [tendsto_iff_dist_tendsto_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h
  rw [dist_comm]
  exact (dist_clip_le ..).trans (by simp)

theorem dense_strip_loops (x : X) :
    Dense {u : C(Y, X) | ∃ r, 0 ≤ r ∧ ∀ z, Strip (u z) x r} := by
  intro u
  refine mem_closure_of_tendsto (tendsto_cut u x) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact ⟨s, hs, strip_cut u x hs⟩

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
