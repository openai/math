module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta
public import OAI.NumberTheory.Langlands.RayDefs

import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Evaluating beta at product probes on beams

See also `RayBeam.BeamDir`. Here the direction is `titsEnd` as there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Topology Rates

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem Rates.tendsto_response [CAT0 X] (ξ : Tits X) (o b : X) :
    Tendsto (fun t => response (ξ.ray o t) t o b) atTop (𝓝 (beta ξ o b)) := by
  refine (ξ.tendsto_Q o b).neg.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [response, Tits.Q, dist_comm o, Tits.dist_ray_base _ _ ht]
  ring

namespace RayBeam

variable [Zero X] [Zero Y]

def cash (r : RayBeam X) (b : X) : ℝ :=
  beta (titsEnd r.point) 0 b

@[simp] theorem cash_zero (r : RayBeam X) : r.cash 0 = 0 := beta_self ..

variable [CAT0 X] [CompleteSpace X] [CAT0 Y] [CompleteSpace Y]

theorem zero_cash (x : X) : (0 : RayBeam X).cash x = 0 := by
  rw [cash, show titsEnd (0 : RayBeam X).point = 0 from
    (0 : Tits X).titsEnd_ray 0, beta, Tits.zero_busemann, neg_zero]

theorem tendsto_cash (r : RayBeam X) (x : X) :
    Tendsto (fun t => response (r.point t) t 0 x) atTop (𝓝 (r.cash x)) := by
  have h : IsGeoRay r.point := .of_dist _ (fun _ _ => r.dist_eq)
  apply (tendsto_response (titsEnd r.point) 0 x).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← r.start, h.titsEnd_ray ht]

theorem cash_eq {r : RayBeam X} {s : RayBeam Y} {x : X} {y : Y}
    (h : ∀ t, 0 < t →
      dist 0 (r.point t) ^ 2 - dist x (r.point t) ^ 2 =
      dist 0 (s.point t) ^ 2 - dist y (s.point t) ^ 2) : r.cash x = s.cash y :=
  tendsto_nhds_unique (r.tendsto_cash x) <|
    (s.tendsto_cash y).congr' <|
      (eventually_gt_atTop 0).mono fun t ht =>
        congrArg (· / (2*t)) (h t ht).symm

theorem cash_scale (r : RayBeam X) (u : ℝ) (x : X) :
    (r.scale u).cash x = |u| * r.cash x := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h : (r.scale 0).point = (0 : RayBeam X).point := by
      funext t
      change r.point (|0| * t) = 0
      rw [abs_zero, zero_mul, r.start]
    rw [cash, h, ← cash, zero_cash, abs_zero, zero_mul]
  apply tendsto_nhds_unique ((r.scale u).tendsto_cash x)
  refine (((r.tendsto_cash x).comp <|
    tendsto_id.const_mul_atTop (abs_pos.mpr hu)).const_mul _).congr (fun t => ?_)
  simp only [Function.comp_apply, id_eq, response, scale]
  rw [mul_left_comm (2 : ℝ), ← div_div, mul_div_assoc', mul_div_cancel₀ _ (abs_ne_zero.mpr hu)]

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

theorem cash_tens (r : RayBeam (State G A)) (s : RayBeam (State G B))
    (x : State G A) (y : State G B) :
    (r.tens s).cash (x ⊗ₑ y) = r.cash x + s.cash y := by
  apply tendsto_nhds_unique ((r.tens s).tendsto_cash _)
  refine ((r.tendsto_cash x).add (s.tendsto_cash y)).congr (fun t => ?_)
  simp only [response, tens]
  rw [← zero_tens_zero, dist_tens_sq, dist_tens_sq]
  ring

theorem cash_gate (e : Gate A B) {r : RayBeam (State G A)} {s : RayBeam (State G B)}
    (h : ∀ t, 0 < t → s.point t = push e (r.point t)) (x : State G A) :
    s.cash (push e x) = r.cash x := by
  refine cash_eq fun t ht => ?_
  rw [h t ht, dist_push, ← push_zero G e, dist_push]

theorem cash_pi {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Parts A D) (r : ∀ i, RayBeam (State G (D i))) (x : ∀ i, State G (D i)) :
    (pi p r).cash (tensPi p x) = ∑ i, (r i).cash (x i) := by
  apply tendsto_nhds_unique ((pi p r).tendsto_cash _)
  refine (tendsto_finsetSum _ fun i _ => (r i).tendsto_cash (x i)).congr (fun t => ?_)
  simp only [response, pi]
  rw [← tensPi_zero p, dist_tensPi, dist_tensPi,
    ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]

variable {R : RateAtlas K} {C : Lab finiteKit}

theorem cash_take (w : PosReal) (r : RayBeam (R.Family G C)) (x : R.Family G C) :
    (r.take w).cash (repeated (x w)) = w.val * r.cash x := by
  apply tendsto_nhds_unique ((r.take w).tendsto_cash _)
  refine ((r.tendsto_cash x).const_mul _).congr (fun t => ?_)
  simp only [response, take]
  rw [dist_repeated, show (0 : State G (R w C)) =
      repeated ((0 : R.Family G C) w) from rfl,
    dist_repeated, RateAtlas.Family.dist_sq_apply, RateAtlas.Family.dist_sq_apply]
  ring

end RayBeam
end OAI.NumberTheory.Langlands.LatticeModifications
